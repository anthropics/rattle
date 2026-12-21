




































































                            m::MayComputeBy::ADefinitionWithHoles { definition },
                            named: definition, ..
                            nothing(),
                            nth: before as u32 + 1,
                        (
                        (m::MayComputeBy::ASealedDefinition { definition }, found)
                        )
                        == Some(open)
                        let definition = definition.clone();
                        let definition = self.judge.el.named_in(&self.here, &whole);
                        None => m::WrittenAs::Nth {
                        reason::Clause::WaitsOn { definition, .. }
                        Some(name) => m::WrittenAs::Named { name },
                        | reason::Clause::AbbreviationWithALine {
                        },
                        },
                    "an equation descends from the index at which its place stands"
                    &[w.var.0.0],
                    &mut seen,
                    (el.metas).first_undetermined_in_what_is_not_zonked(el.terms(), written, false)
                    ) => {
                    .count();
                    .el
                    .filter(|f| f.implicit.is_none())
                    .into_reason();
                    .iter()
                    .named_as_shown(&crate::message::antt_syntax::term(&term)),
                    .take(k)
                    .waits_on_as(&self.here, self.judge.st, part, reason::Waits::AValue)
                    // (a twin is shown by the name of the `abbrev` whose body it holds)
                    _ => (m::MayComputeBy::SomethingElse, nothing()),
                    another_form = true;
                    constructor: self.con(c),
                    crate::elab::shows::unify::occurs_in(el.terms(), &el.metas, meta, written)
                    cx = cx.alias(level, spelled, el.binder_id(*token));
                    field: k as u32 + 1,
                    field: now.map(|now| self.term(now)),
                    let d = el.seen.whose_twin(d).unwrap_or(d);
                    LocalElim | Column | IndirectSlot | Split | AbsurdSplit | Opening,
                    name: name.map(|name| el.named_as_shown(&crate::names::shown(name))),
                    None
                    None => (m::MayComputeBy::SomethingElse, nothing()),
                    None => (m::MayComputeBy::SomethingElse, nothing()),
                    one.made_for = Some(crate::elab::shows::MadeFor::AMatchedArgument(*argument));
                    place.index, e.index,
                    Premise::TypeHead,
                    return label;
                    self.here.lvl().0,
                    self.judge.el.terms(),
                    Some(
                    Some([KernelRef::Def(d), KernelRef::Field(d), KernelRef::Sealed(d)])
                    Some(variable) => (m::MayComputeBy::AnOuterVariable { variable }, nothing()),
                    Some(whole) => {
                    written,
                    written: match implicit {
                    }
                    }
                    },
                (
                (_, Premise::GoalHead) => ci::LooksInto::TheExpectedType,
                (cx.lvl().0.checked_sub(x.0.0 + 1)).and_then(|index| cx.k.lookup(st, index));
                )
                ) => ci::LooksInto::TheTypeOfWhatIsMatched,
                );
                .el
                .filter(|name| !self.is_read_as_something_else_in_a_pattern(&place, name));
                .filter(|name| field.implicit.is_none() && !taken.contains(name))
                .into_reason(),
                .into_reason();
                .show_two_vals_metas_capped(&self.here, self.judge.st, ty, &a, &b);
                .waits_on(&self.here, self.judge.st, ty)
                .waits_on_as(&self.here, self.judge.st, v, reason::Waits::AValue)
                // (a binder of the match is no reason why anything should compute)
                // (of a level: that it is the first thing open there)
                // (the case to write has a place for each declared field, then one for each dimension, after the constructor's own)
                _ => ci::LooksInto::WhatIsOpen,
                _ => el.module_prefix_of(&g).unwrap_or((0, 0)),
                _ => {
                actual: a,
                actual: term(&first),
                arguments: 1,
                asked.extend(named);
                at += 1;
                call,
                call: *self.call(call),
                component: k as u32 + 1,
                constructor: Box::new(self.con(c)),
                constructor: Box::new(self.con(c)),
                constructor: self.con(c),
                constructor: self.con_in_a_pattern(c),
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                crate::elab::shows::derived::mentions_any_seen(
                cx = cx.bind_hidden(st, spelled, ty);
                debug_assert_eq!(
                entry,
                EntryKind::Cube => m::EntryKind::Cube,
                EntryKind::Equation => m::EntryKind::Equation,
                EntryKind::Hypothesis => m::EntryKind::Hypothesis,
                EntryKind::Variable => m::EntryKind::Variable,
                expected: b,
                expected: term(&second),
                false => self.unnamed.borrow_mut().truncate(had),
                field: k as u32 + 1,
                field: self.a_label(label),
                fits &= var.0 == self.here.lvl();
                head: None,
                holds: m::SkeletonHolds::Dimension { name: None },
                holds: m::SkeletonHolds::Variable {
                if let (None, Some((_, argument))) = (&one.made_for, argument) {
                if let Some(token) = name {
                implicit: (field.implicit.as_ref()).map(|binder| el.named_implicit(binder)),
                implicit: None,
                KernelRef::Con(_) => (0, 0),
                left += place.holds.parts();
                left -= 1;
                let (reason, places) = why.into_reason();
                let (ty, level) = (tele.next_type(st).expect("counted"), cx.lvl());
                let argument = (self.matched.iter()).find(|(x, _)| x.0.0 == one.level);
                let before = fields
                let fields = whole.places.get(1..).unwrap_or_default();
                let found = (self.judge.el)
                let implicit = fields.get(k).and_then(|field| field.implicit.clone());
                let mut seen = crate::hash::Map::default();
                let name = (self.judge.el.def_read(def)).map(|d| d.name.to_string());
                let name = self.judge.el.terms().name(name);
                let outer = level < self.judge.of.gamma;
                let outer = std::mem::replace(&mut self.here, under);
                let Some(place) = label.places.get(at) else {
                let spelled = name.map_or_else(|| el.terms().name("_"), |token| el.name(token));
                let ty = self.term(dom);
                let whole = self.case_to_write(c).case;
                let written = self.here.k.quote(self.judge.st, ty);
                let written = |f| names[labels.iter().position(|it| it == f)?];
                m::PatStep::Con {
                match found.0.0.first() {
                match name.filter(|_| !self.judge.el.seen.is_an_axiom(def)) {
                match self.variable(MVar(level)).filter(|_| outer) {
                name: self.field(f),
                names = fields.iter().map(written).collect();
                None => m::HypothesisOf::Record,
                one
                one: term(&first),
                one_element,
                one_element,
                operator: false,
                operator: self.con_in_operator_form(c),
                other: term(&second),
                parts: fields.len() as u32,
                place,
                place: self.pat_place(place),
                place: self.target_place(path),
                places,
                refuse(text.compared.because(reason)).with_related(places)
                return label;
                return None;
                return None;
                return nothing;
                return Some(ci::LooksInto::TheTypeOfAnArgument { ty });
                said.extend(more.0);
                SegEntry::Cube(dims) => dims.iter().map(|d| (d.0, Val::INTERVAL, "i")).collect(),
                SegEntry::Variable(bound) => vec![(bound.var, bound.ty, "x")],
                self.here = outer;
                self.here = self.here.bind_hidden(self.judge.st, name, ty);
                self.judge
                self.target_place(place).path
                Some(now) => m::HypothesisOf::Field {
                tele = tele.advance(cx.k.value(st, 0));
                Tm::Con(c, _) => Some([KernelRef::Con(c); 3]),
                Tm::DataTy(s, _) => Some([KernelRef::Sort(s); 3]),
                Tm::Def(d, _) => {
                Tm::RecordTy(r, _) => Some([KernelRef::Record(r); 3]),
                Tm::Var(_) | Tm::App(..) => None,
                true => shown.push(m::Hypothesis { shown_as, what: of }),
                typed_over_before: first_is_typed_over_it,
                TypeOrValue::Type => m::TypeOrValue::Type,
                TypeOrValue::Value => m::TypeOrValue::Value,
                undeclared = true;
                Undetermined::Level(_) => {
                Undetermined::Meta(meta) => {
                | crate::elab::shows::own_item_named(seen, name)
                }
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
                };
            "a constructor of which a match's refusal speaks has been read"
            "a data type of which a match's refusal speaks has been read"
            && !matches!(view(self.judge.st, dom), View::PrfType(_))
            && (self.judge.el.seen).names_a_part_at(&self.judge.el.place(), &name);
            && branches.len() == 1
            && crate::fixity::is_operator_name(bare)
            && el.seen.in_operator_form_at(&el.place(), whole, bare)
            && let Some((_, k)) = branches.pop()
            && self.judge.st.meta_at_the_head(forced) == Some(meta)
            &self.here,
            &self.here,
            &shown,
            &shown.printed,
            (_, Some(def)) => {
            (self.judge.el.data_read(s.data)).map(|d| d.sorts[s.sort as usize].name.to_string());
            (self.judge.el.seen.def_body_alone_read(*d)).is_some_and(|it| it.is_assumed())
            (Some(level), _) => {
            ),
            ..
            ..ShownMetas::default()
            .and_then(|h| self.judge.field_written_with(h))
            .collect()
            .collect()
            .collect();
            .collect();
            .copied()
            .count()
            .data_read(c.data)
            .el
            .el
            .filter(|(.., bound)| !bound)
            .filter(|r| self.judge.el.binder_id(*r).nameable());
            .filter(|shown_as| names.iter().any(|name| **name == shown_as.spelled()))
            .filter_map(|(q, _)| self.variable(q))
            .filter_map(|names| names.get(x.0 as usize))
            .filter_map(|names| names.get(x.0 as usize).copied())
            .find(|(y, _)| *y == x)
            .find(|t| (clause.start..clause.end).contains(&el.toks.span(*t).start))?;
            .flat_map(|d| &d.sorts[sort.sort as usize].cons))
            .flatten()
            .into_reason()
            .is_some_and(|sort| !matches!(sort, Sort::Kan))
            .iter()
            .judge
            .map(|(_, stands)| stands.clone())
            .map(|binder| self.judge.el.named_implicit(binder))
            .map(|d| d.con(c).name.to_string());
            .map(|mut one| {
            .matches('(')
            .min_by_key(|&&token| self.judge.el.toks.span(token).start.abs_diff(near.start))
            .named_in(&self.here, whole.as_deref().unwrap_or("…"))
            .saturating_sub(text.matches(')').count());
            .then(|| self.here.k.check_sort(st, ty).ok())
            .waits_on(&under, self.judge.st, rest)
            // (a constructor prints its fields only: the block's parameters are its data type's)
            // (a sealed constant stands under its `out_s`; so do a `coe`, an `hcom`, a `cap` or a `vproj` on a neutral: which it is, `waits_on` looks)
            // (printing counts, so each is printed before the prints choose)
            // (what stands past a face's proof is a type under that face alone)
            [a, b],
            _ => (Reason(Vec::new()), Vec::new()),
            _ => false,
            _ => None,
            _ => {
            another_form |= (g.telescope.iter().skip(params as usize)).any(Option::is_some);
            another_form |= g.level_names.len() > levels as usize;
            argument: place.column as u32 + 1,
            asked: asked(parts.by),
            asked_of: match parts.asked_of {
            at,
            at: c.at,
            at: c.at,
            before: w,
            callee,
            case: m::Skeleton {
            column.implicit = field.implicit.clone();
            compared,
            compared,
            compared: self.compared_with_its_copy(parts.differs, &parts.copies),
            constructor: el.named_so(&written, None),
            crate::elab::shows::matches_sem::forms::constructor_to_write(el.seen, &el.place(), g)
            crate::elab::shows::view(self.judge.st, rest)
            crate::elab::shows::view(self.judge.st, rest)
            CubeOrigin::Argument => m::CubeOrigin::Argument,
            CubeOrigin::Constructor(c) => m::CubeOrigin::Constructor {
            CubeOrigin::Goal => m::CubeOrigin::Goal,
            data: c.data,
            Derived::Ap(c) => m::Derived::Ap {
            Derived::Below => m::Derived::Below,
            Derived::NoConfusion | Derived::NoConfusionAt(_) => m::Derived::NoConfusion,
            Derived::RecBelow => m::Derived::RecBelow,
            el.branches(&self.here, st, face)
            el.constructor_spelled_like(st, token, ty?, or_near)
            empty: None,
            end: at.end + closing as u32,
            entry.name = Some(self.judge.el.named_at(r));
            false => m::Sides::EitherWay {
            false => m::Sides::EitherWay { one: a, other: b },
            false => ShownTerm::NotWritten(NotWritten::ItsVariablesAreGone),
            false => written.into_owned(),
            FieldLabel::Place(k) => self.judge.el.label_named(&k.to_string()),
            FieldLabel::Word(f) => self.judge.el.label_named(&self.spelled(f)),
            fields.push(m::SkeletonPlace {
            fields.push(m::SkeletonPlace {
            first,
            for (var, ty, name) in binders {
            for name in &names {
            hangs_on: first.map(|entry| m::HangsOn {
            HeadKind::Stuck => (self.judge.el)
            holds: m::SkeletonHolds::Con {
            holds: m::SkeletonHolds::Con { parts, .. },
            if !seen.insert(t) {
            if fields.len() != names.len() {
            if let Some(labels) = &labels {
            if let View::PrfType(_) = view(self.judge.st, dom) {
            if more.0 != said {
            if names_it {
            implicit: None,
            index: e.index as u32 + 1,
            index: place.index as u32 + 1,
            judge.el.terms().args(&[]),
            k.conv_at(judge.st, at, one, other).then_some(())?;
            kind: m::EntryKind::Variable,
            kind: match e.kind {
            let (el, st) = (&*self.judge.el, &mut *self.judge.st);
            let (levels, params) = match g.kernel {
            let (more, named) = (self.judge.el)
            let [at, one, other] = app.args[..] else {
            let binders: Vec<(MVar, Val, &str)> = match entry {
            let bound =
            let el = &*self.judge.el;
            let fields = tele.labels(st);
            let had = self.unnamed.borrow().len();
            let item = match ts.get(t) {
            let labels = labels.map(|_| el.fields_as_data(&fields));
            let member = self.judge.members.get(c.of.0 as usize);
            let mut left = 1;
            let name = (field.name.as_deref())
            let name = member.map(|member| member.of.name).or(self.judge.callee);
            let named = |token: &Option<crate::token::TokIx>| token.map(|t| el.named_at(t));
            let names_it = match open {
            let of = match of {
            let Some(column) = label.places.get_mut(at) else {
            let Some(g) = el.seen.row_of_kernel(&item) else {
            let Some(mut tele) = bound.and_then(|it| st.record_tele(it.ty)) else {
            let Some(shown_as) = self.variable(x) else {
            let Some(shown_as) = self.variable(x) else {
            let ty = st.within(2_048, |st| st.head_in_a_share(ty));
            let value = under.k.value(self.judge.st, 0);
            let value = under.k.value(self.judge.st, 0);
            let View::Data { app, .. } = view(judge.st, ty) else {
            let written = under.k.quote(self.judge.st, dom);
            match names.iter().any(|name| **name == shown_as.spelled()) {
            name: self.variable(e.var),
            name: self.variable(x),
            named.extend(item.filter(|item| !named.contains(item)));
            None => (self.entry_of(parts.w), parts.last.map(|x| self.entry_of(x))),
            None => crate::matter::Compared::Types,
            None => label,
            None => self.con(c),
            None => self.judge.el.named_as_shown("_"),
            not_in_scope: shows.not_in_scope,
            number: c.id.0 - first + 1,
            path: e.place.map(|place| {
            path: place.path.iter().copied().map(step).collect(),
            path: place.path.steps().into_iter().map(step).collect(),
            PatStep::Con(c, k) => {
            PatStep::Tuple(_, label) => m::PatStep::Field {
            PatStep::Tuple(at, FieldLabel::Place(k)) if at == k => m::PatStep::Tuple {
            printed.printed.iter().map(|(t, _)| *t).collect();
            puts.push((q, k.eval(judge.st, refl)));
            puts.push((x, tele.record(st)));
            ReachStart::Block => m::ReachStart::Block,
            ReachStart::Call {
            ReachStart::Index(path) => m::ReachStart::Index {
            reason: Reason(Vec::new()),
            reason: Reason(Vec::new()),
            reason: Reason(Vec::new()),
            refl,
            rest = self.judge.st.inst(cod, value);
            rest = self.judge.st.inst(cod, value);
            return (m::MayComputeBy::SomethingElse, nothing());
            return at;
            return false;
            return label;
            return label;
            return None;
            return nothing;
            return Some(match (by.rule, by.premise) {
            scrutinee: self.term(e.scrutinee.value),
            second,
            self.function_named(name.unwrap_or(self.judge.of.name))
            self.here = self.here.assuming(k, written);
            self.judge
            self.judge.st,
            self.judge.st,
            shown,
            ShownTerm::Term(term) | ShownTerm::Clipped(term, _) => Some(
            sides,
            sides,
            sides,
            sides: m::Sides::EitherWay { one, other },
            Some((w, first)) => (self.entry(w), first.map(|e| self.entry(e))),
            Some((w, Some(first))) => first.ty.is_some_and(|ty| {
            Some(_) => crate::matter::Compared::Values,
            Some(c) => self.as_the_case_of(label, c, true),
            Some(token) => self.judge.el.named_at(token),
            Some(written) => el.named_so(&written, whole.as_deref()),
            sort: declared.con(c).sort,
            split: None,
            stands: self.stands_at(e.var),
            stands: self.stands_at(x),
            start: at.start,
            taken.extend(name);
            target: self.term(e.target.value),
            TargetStep::Con(c, k) => m::TargetStep::Con {
            TargetStep::Field(f) => m::TargetStep::Field {
            told.push((shown_as, names.iter().map(named).collect(), labels));
            true => format!("({written})"),
            true => m::Sides::Demanded {
            true => m::Sides::Demanded {
            true => self.term(b),
            ts.each_child(t, &mut |c| work.push(c));
            ty,
            ty: at,
            ty: at.map(|at| self.term(at)),
            ty: e.ty.map(|ty| self.term(ty)),
            ty: None,
            ty: self.term(e.ty),
            ty: self.term(t.ty),
            ty: ty.map(|ty| self.term(ty)),
            under = under.bind_hidden(self.judge.st, name, dom);
            under = under.bind_hidden(self.judge.st, name, dom);
            use Rule::{AbsurdSplit, Column, IndirectSlot, LocalElim, Opening, Split};
            value: self.term(t.value),
            values: [a, b],
            variable: el.named_at(token),
            View::Data { .. } => HeadKind::Data,
            View::Ext(_) => HeadKind::Ext,
            View::Flex(..) | View::Other(_) => HeadKind::Stuck,
            View::IType | View::CofType | View::PrfType(_) => HeadKind::Former,
            View::Pi { .. } => HeadKind::Pi,
            View::Record { .. } => HeadKind::DeclaredRecord,
            View::RecTy(_) | View::Labeled(_) => HeadKind::Record,
            View::SubTy(_) => HeadKind::Subtype,
            View::Type => HeadKind::Universe,
            what.words(),
            while left > 0 {
            whole.is_some(),
            whole.is_some(),
            whose,
            written: self.quoted(self.with_its_brackets_closed(whole)),
            |why| {
            || place.where_names.iter().any(|w| **w == *name)
            || seen.header_says(crate::elab::shows::OfTheHeader::InAPattern, name)
            || seen.names_a_part_at(place, name)
            || seen.the_prelude_has(name)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => m::ReachStart::Call {
            })
            }),
            }),
            }),
            });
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
        !el.toks.minted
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
        &self,
        &self,
        &self,
        (!el.holds_something_open(ty))
        (!puts.is_empty()).then(|| judge.under(&self.here, &puts, [a, b]).into())
        (a, b, ty): (Val, Val, Option<Val>),
        (declared
        (el.metas).first_undetermined_in_what_is_not_zonked(el.terms(), written, false)
        (nth.and_then(|nth| of.written.get(nth)?.get(column as usize))).is_some_and(Option::is_none)
        (Reason(said), asked)
        (self.equations.clone().into_iter())
        (self.implicit_binders(c).iter().flatten())
        (self.judge.el)
        (self.judge.el).noting_what_has_holes(
        (self.judge.names.iter().chain(of_the_functions))
        (self.stands.iter())
        (self.unnamed.borrow_mut()).extend(known.not_in_scope.iter().cloned());
        (undeclared, another_form)
        (values, told)
        )
        ));
        );
        );
        );
        .collect()
        .map(|&con| self.con(ConRef { data, con }))
        // (a print whose term is not at hand is not vouched for)
        // (a variable that the text cannot name where the refusal stands, one that a nearer binder hides say, is shown by a name that is no source text: the elaborator's own finding)
        // (An inferred type, as under `t ← o`, shows its data type only once computed.)
        // (by the read-back: it only adds words)
        // (Each clause, or case, numbers its own names: the one meant is the one that stands nearest. `Judge::names` are a local form's, or those of the function whose body was
        // (its scope has ended in the judge by now; the refusal's own context still has it)
        // (the clauses of a `mutual` block are numbered through, and a reader counts within one function)
        // each column takes its field's binder, where the field is implicit (the label is flat: a column's places are itself and those of its parts)
        // read last: a refusal that is made before any body is read goes by the functions' own lists.)
        are: [SideIs; 2],
        are: [SideIs; 2],
        at: Span,
        at: Span,
        Box::new(m::Call {
        Box::new(m::ComparedAt {
        Box::new(m::Equation {
        Box::new(m::NotBefore {
        Box::new(match start {
        by: Asked,
        by_clauses: bool,
        c: ConRef,
        clause: Span,
        copies: &Segment<K>,
        crate::fixity::is_operator_name(name)
        cs.into_iter().map(|c| self.clause(c)).collect()
        debug_assert!(
        debug_assert!(
        demanded: bool,
        demanded: bool,
        differs: Differs<K>,
        differs: Differs<K>,
        else {
        entry
        es.into_iter().map(|e| self.entry(e)).collect()
        for &(q, ty) in &self.equations {
        for (x, mut names, labels) in tuples {
        for (x, of) in self.hypotheses.clone() {
        for _ in 0..declared.map_or(0, |declared| declared.dims) {
        for entry in &copies.entries {
        for field in &whole.places[1..] {
        for field in declared.iter().flat_map(|declared| &declared.fields) {
        for item in named {
        for v in values {
        head_kind(match view(self.judge.st, ty) {
        if !at.holds_in(src) {
        if !forced.stuck() || self.judge.st.meta_at_the_head(forced).is_some() {
        if label.head.is_some() || label.arguments != *parts || may_be_whole {
        if let crate::elab::shows::cubical::Branches::Split(mut branches) =
        if let Some(r) = written {
        if let Undetermined::Meta(meta) = open
        is_bare.then(|| crate::matter::overlapping_clauses::Meant {
        its_fields: bool,
        label
        label.arguments = 1;
        label.places.insert(0, whole.places[0].clone());
        let (_, _, c) = like.or_else(|| {
        let (a, b) = (self.term(a), self.term(b));
        let (a, b, at) = differs.into_parts();
        let (a, b, at) = differs.into_parts();
        let (data, declared) = (sort.data, self.judge.el.data_read(sort.data));
        let (data, place) = (el.seen.directory(), el.place());
        let (el, st) = (&*self.judge.el, &mut *self.judge.st);
        let (el, st) = (&*self.judge.el, &mut *self.judge.st);
        let (el, st) = (&*self.judge.el, &mut *self.judge.st);
        let (judge, k, mut puts) = (&mut *self.judge, &self.here.k, Vec::new());
        let (mut fields, mut taken) = (Vec::new(), Vec::new());
        let (mut named, mut seen) = (Vec::new(), crate::hash::Set::new());
        let (mut puts, mut told, mut cx) = (Vec::new(), Vec::new(), self.here.clone());
        let (mut said, mut asked) = (Vec::new(), Vec::new());
        let (mut undeclared, mut another_form) = (false, hidden || printed.printed.is_empty());
        let (mut under, mut rest) = (gamma, self.function().ty);
        let (mut under, mut rest) = (self.here.clone(), whole);
        let (one, at) = (self.term(a), at.map(|at| self.term(at)));
        let (part, shows) = (self.judge.el).shown(&self.here, self.judge.st, &v, false);
        let (w, first) = match parts.told {
        let [(first, mut shown), (second, more)] =
        let a_part = !name.contains(['.', antt_text::atoms::HOLE])
        let after = &src[at.end as usize..];
        let antt_values::View::OutS(x) = st.m.view(forced) else {
        let assumed = (self.judge.st.reference(head).map(|it| it.0)).filter(|d| {
        let bare = whole.rsplit('.').next().unwrap_or(whole);
        let callee = self.judge.local.is_none().then(|| {
        let closing = after.chars().take(open).take_while(|c| *c == ')').count();
        let compared = (text.ty, text.values);
        let compared = m::ComparedAt {
        let declared = (data.global_of_conref(c)).and_then(|g| data.constructors_of_any(g));
        let declared = self.judge.el.data_read(c.data)?;
        let el = &*self.judge.el;
        let el = &*self.judge.el;
        let el = &*self.judge.el;
        let el = &*self.judge.el;
        let el = &*self.judge.el;
        let first = firsts.find(|first| *first <= c.id.0).unwrap_or(0);
        let first_is_typed_over_it = match &parts.told {
        let forced = self.judge.st.head_in_a_share(part);
        let forced = self.judge.st.head_in_a_share(v);
        let forced = self.judge.st.head_in_a_share(whole);
        let head = self.judge.st.spine(forced).head;
        let hidden = by_clauses && !printed.not_in_scope.is_empty();
        let index = self.here.lvl().0.checked_sub(x.0.0 + 1)?;
        let is_bare = el.seen.directory().constructors_of_any(c)?.is_bare();
        let known = self.as_the_match_knows_them(&listed);
        let like = el.constructor_spelled_like(st, token, ty, or_near);
        let listed = ShownMetas {
        let marked: Vec<crate::elab::shows::NotInScope> = (shown.not_in_scope.iter().cloned())
        let may_be_whole = !its_fields && label.arguments <= 1;
        let member = self.member.and_then(|i| self.judge.members.get(i));
        let mut at = 0;
        let mut entry = self.entry(field);
        let mut firsts = self.judge.members.iter().rev().map(|m| m.first_clause);
        let mut fits = true;
        let mut places = vec![m::SkeletonPlace {
        let mut shown = listed.clone();
        let mut shown = Vec::new();
        let mut unbound: Vec<_> = (self.opened_arguments.iter())
        let mut work: Vec<antt_terms::syntax::TmId> =
        let name = self.spelled(self.judge.el.name(name));
        let named = (c, whole.as_deref().unwrap_or("…"));
        let names: Vec<&String> = names.collect();
        let names: Vec<&String> = names.collect();
        let nothing = (Reason(Vec::new()), Vec::new());
        let nothing = || (Reason(Vec::new()), Vec::new());
        let nth = of.calls.iter().position(|it| it.0.at == c.at);
        let of = &self.judge.of;
        let of_the_functions = self.judge.members.iter().flat_map(|m| m.names.iter());
        let of_the_functions = self.judge.members.iter().flat_map(|m| m.names.iter());
        let open = text
        let other = match fits {
        let outer = self.here.clone();
        let outside = self.here.clone();
        let parts = no.into_parts();
        let refl = judge.el.seen.prim()?.refl;
        let refl = judge.el.terms().add(antt_terms::syntax::Tm::Con(
        let seen = self.judge.el.seen;
        let shown = self.as_the_match_knows_them(&text.shown);
        let sides = [(are[0].words(), &*texts.0), (are[1].words(), &*texts.1)];
        let sides = match demanded {
        let sides = match demanded {
        let Some(data) = el.data_read(c.data) else {
        let Some(gamma) = self.judge.gamma.clone() else {
        let Some(m::SkeletonPlace {
        let src = self.judge.el.src;
        let st = &mut *self.judge.st;
        let step = |step: PatStep<K>| match step {
        let step = |step: TargetStep<K>| match step {
        let term = |part: &Part| ShownTerm::of(part);
        let text = at.text(src);
        let texts = (first.print(), second.print());
        let token = (self.judge.names.iter().chain(of_the_functions))
        let ts = el.terms();
        let tuples = std::mem::take(&mut self.tuples);
        let ty = self.here.k.quote(st, ty);
        let ty = st.var_lvl(x).and_then(|_| st.m.type_of(x).some())?;
        let value = self.here.k.value(self.judge.st, index);
        let values = self.judge.under(&cx, &puts, values);
        let what = match ty {
        let whole =
        let whole = &data.con(c).name;
        let whole = el.data_read(c.data).map(|d| d.con(c).name.to_string());
        let whole = self
        let whole = self.case_to_write(c).case;
        let whole = self.judge.el.ast.with_the_blocks_begun_at(c.at);
        let whose = self.judge.el.whose(&shown);
        let written = (el.seen.directory().global_of_conref(c)).and_then(|g| {
        let written = (self.token_of(h, near))
        let written = crate::names::written(&name);
        let written = self.here.k.quote(self.judge.st, v);
        let written = self.here.k.quote(st, face);
        let written = super::super::forms::constructor_to_write(el.seen, &el.place(), c)?;
        let x = st.m.open(x);
        m::Clause {
        m::ComparedAt {
        m::Entry {
        m::Entry {
        m::Missing {
        m::PatPlace {
        m::TargetPlace {
        m::Valued {
        match (self.judge.st.var_lvl(head), assumed) {
        match head {
        match label {
        match origin {
        match self.judge.cases_of {
        match self.term(value) {
        match self.token_of(x, near) {
        match wanted {
        match written {
        member.map_or_else(|| self.judge.of.clone(), |member| member.of.clone())
        mut label: m::Skeleton,
        name: &str,
        names: impl Iterator<Item = &'n String>,
        names: impl Iterator<Item = &'n String>,
        None
        OfTheText {
        open: crate::elab::shows::meta::Undetermined,
        or_near: bool,
        outside
        part: Val,
        place: &crate::elab::shows::Place,
        places.append(&mut fields);
        printed: &ShownMetas,
        refuse: impl Fn(Box<m::ComparedAt>) -> ElabError,
        self.compared_as_the_text_has_them(differs.into_parts(), demanded, at, are)
        self.here = cx;
        self.here = outer;
        self.judge
        self.judge.el.compute_sides_later(
        self.judge.el.constructor_named(Some(&self.here), named)
        self.judge.el.named_as_shown(&match a_part {
        self.judge.el.named_bare(&self.spelled(f), None)
        self.judge.el.quoted_span(at)
        self.judge.el.terms().name_str(name).to_string()
        self.judge.el.the_sides_are(what, are);
        self.named_by_its_print(value)
        shown
        shown
        shown.extend(more);
        shown.not_in_scope = marked.into();
        ShownTerm::of(&part)
        Some(self.term(ty))
        Some(SortRef {
        Span {
        text: &OfTheText,
        ty: Val,
        unbound.dedup_by_key(|(argument, ..)| *argument);
        unbound.into_iter().map(|(_, x, _)| x.clone()).collect()
        use antt_terms::syntax::Tm;
        use crate::elab::shows::KernelRef;
        use crate::elab::shows::meta::Undetermined;
        v: Val,
        while let crate::elab::shows::View::Pi { name, dom, cod } =
        while let crate::elab::shows::View::Pi { name, dom, cod } =
        while let Some(t) = work.pop() {
        whole: Val,
        x: PatVar,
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
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }) = whole.places.first()
        });
        });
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
        }];
    ) -> (bool, bool) {
    ) -> (m::MayComputeBy, (Reason, Vec<Related>)) {
    ) -> bool {
    ) -> ElabError {
    ) -> m::ComparedAt {
    ) -> m::Skeleton {
    ) -> OfTheText {
    ) -> OfTheText {
    ) -> Option<ci::LooksInto> {
    ) -> Option<crate::elab::shows::meta::Undetermined> {
    ) -> Option<crate::matter::overlapping_clauses::Meant> {
    ) -> Vec<m::Hypothesis> {
    ) -> Vec<NamedItem> {
    /// (`ShownMetas::not_in_scope`). The print is not scanned for a dot: a whole path is source text, so a dot marks nothing.
    /// [`Reads::compared_of_the_text`], of two values and their type that come with no token: the crate has not compared them (13.7: the kernel does, later).
    /// [`Reads::pat_var`]: the token at which the name is bound.
    /// [`Reads::stuck_on`] of two values, each definition once.
    /// [`Reads::stuck_on`] of what is left of the function's declared type after all the arguments that it has. Nothing where a proof `[φ]` stands among them: what stands under a face may not be
    /// `a` and `b` with the match's index equations proved by `refl`: each live binder that is an equation's proof is put to `refl`. None where there is no such binder; where the two sides of one
    /// `by_clauses`: the match is a function's by clauses, so that the refusal's context has the text's names; of the binders of a case of an `elim` expression the elaborator's finding says nothing.
    /// `demanded`: the first of the two is what the text gives, and the second what is demanded of it (19.3; 18.2's table).
    /// `Elab::noting_what_has_holes`, the definitions that stand by their signatures alone. `refuse` makes the refusal around the comparison.
    /// `f (dl n i) (a , b) = suc a`: a face is checked above the node that takes the tuple apart, so the two values speak of the argument whole, `suc x.0`, by a name that antt has made up: the
    /// `its_fields`: the label is known to hold `c`'s fields. Otherwise a label of one column, or of none, may hold the whole pattern, and stays as it is.
    /// `label`, made among the cases of one constructor under a written motive, as the case that the text writes ([`Reads::as_the_case_of`]). As it is, anywhere else.
    /// `printed`: the term that was printed, and what the elaborator found of the print (`Elab::show_two_vals_metas_capped`): a value read back otherwise can hold what the print has computed away.
    /// `values`: `suc a`. With the values comes each variable that was so replaced, as it was shown, with its components' names (none at a blank): for the label. A variable whose type is no
    /// `where` block), and so is read as a constructor or refused; or it is a part of the name of an operator in scope; or it is an operator's name itself,
    /// A binder of the crate's, by the name by which the message's terms show it; none if its scope has ended.
    /// A binder of which the crate told no more than that: a variable, as far as is known.
    /// A comparison OF THE TEXT's (18.2's second table): the two are printed together, so that they are told apart where they would print alike, and jobs are recorded by which the session,
    /// A constructor as a PATTERN of the declaration's text writes it, so that what a message proposes can be pasted: by the rules of `crate::elab::shows::matches_sem::forms::constructor_to_write`, which every proposal
    /// A field's label is no item: it has no whole name.
    /// A function that is being compiled, as a clause that stands where its clauses stand writes it before its arguments: a bare word that is a part of the name of an operator in scope stands in
    /// A name that a left-hand side binds, as its author wrote it: `near` is a place in its clause.
    /// A value beside its copy at fresh variables (6.2). The copies ended with the question, so the refusal's context lacks them: they are bound anew, at the levels at which they stood, for
    /// after the task, says what the two compute to and looks for the abstract definitions that they are stuck on. With the data come the two parts, for the error's own `sides` where the
    /// an entry's old binder, with the one by which it was bound again: the old one is shown as the new ([`names::Named::bound_again`])
    /// arguments before it. None where no argument's type names it.
    /// beside which what is proposed might not be read.
    /// cannot be followed of it. It is told as what it is.
    /// comparison has an expected side. `are`: what the first and the second are, as data: the session's clause takes its words from them.
    /// crate makes its refusal once that scope has ended: read back outside it, `loop j` is not `base` on `j = 0`, and the two are told to differ where they are one. Nothing is done where
    /// evaluated without it.
    /// expression, as the case of `c` that the text writes: `ibp m true i`. As it is, where it holds a pattern of `c` already, or has other columns than `c` has fields and dimensions.
    /// form that is not known to print as it is written. Vouched for: variables, declared definitions, point constructors and types, and their applications, if the items take no implicit or
    /// From here on the reader's context assumes `face`; what comes back is the context as it was, for whoever calls to put back. The two sides of a face check were compared under the face (14.5), and the
    /// goes by. Where nothing can write it: as a term shows it, in a mark.
    /// implicit field is left out.
    /// In what the value `v`, as a message shows it, is not source text, as far as its forms tell: whether it names an item that nobody declared, which cannot be written at all; and whether it holds a
    /// level argument beyond the parameters of the `module _` blocks that they are met inside, which are neither written nor printed there. (A projection prints as it is written, but is not
    /// of 4.5's refusal: the place at which a tuple stands beside a constructor
    /// Of an `elim` expression that waits for `open`: what of the TEXT the match has to look into. `whole` is the first value that antt-matches asked about, by the question `by`. If `whole` is stuck
    /// of the equations do not convert, so that `refl` is no proof of it; and where a stop is met on the way. (A case that is matched at a fixed index carries its equations' proofs as variables, and what is compared at its faces is stuck on
    /// on `open`, `by` says which text it is. Else it may be the form's own function type, which nobody wrote: of that, the type of the first argument that names `open`, shown under the
    /// parentheses, `(x)`.
    /// record type of as many fields stays as it is.
    /// report's `related`, by which the session tries the `unfolding` line. Nothing at any other head.
    /// spelled as a constructor would be read as that constructor, and a second field of one name would bind the name twice. A field with no name, and a path constructor's dimension, are blanks; an
    /// text has none for it. Here each component of such a variable is bound anew, at the end of the refusal's context and under the text's name, and their tuple is put for the variable in
    /// the arguments, still variables here, that the function's clauses match ([`names::Named::matched`])
    /// The case of the constructor `c` as an `elim` expression writes it before its `↦`, to be pasted. A field goes by its declared name only if a pattern binds that name, and binds it once: one that is
    /// The constructor of `ty` that the name `x` of the clause at `clause` is spelled like, or if `or_near` nearly ([`crate::elab::shows::Elab::constructor_spelled_like`]), if the file can write it in the name's place.
    /// The constructors of a data type, in the declaration's order; none if the declaration cannot be asked for any more.
    /// The data type to which a constructor belongs; none if its declaration cannot be read.
    /// the face holds already, cannot hold, or is a disjunction.
    /// The field `r` of a case's `(r → h)`, under the name that the text gives it there. (Such a refusal is made before the case has a state: its label has no place to read the name off.)
    /// The first thing that is open in `v`: a term's metavariable, or a level's. No hole.
    /// the function in whose clauses the refusal lies, among those that are compiled together
    /// The function of which the refusal is told: the one in whose clauses it lies; otherwise the one that the judge has in hand.
    /// The head form of the type `ty`; stuck, where the judge does not answer.
    /// The implicit arguments that the match has opened and no clause binds, each once.
    /// The implicit fields of a constructor, in order.
    /// the length of the reading. Where they would not come to stand there, the copy is not written: a value that names a level beyond its context cannot be read back.
    /// The live binders that are hypotheses of the recursion. `Some` marks one field's hypothesis and holds what stands at the field's place now, where that is known; `None` marks the record of them all.
    /// the live binders that are the proof of an index equation, each with its type
    /// The refusal of a comparison of the text's, closed by its reason: what each `?N` that the two sides show stands for, which variables the text cannot name, and, by
    /// The span of an application whose last argument stands in brackets ends inside the bracket, so that a quotation of it would be cut: `g (h t`. This is the span
    /// the variables that [`Reads::term`] has shown and the text cannot name, as the match knows them
    /// the variables that the clause in hand writes as a tuple of names ([`names::Named::tuples`])
    /// the whole arguments that the match has opened, each with its number, from 1, its name, and whether a clause binds it ([`names::Named::opened`]); once for each of its components
    /// them: `Bool.no_confusion ℕ false false q (…)`. Where unification has used every equation up the proofs hold by `refl`.)
    /// Those of the equations' proofs that are shown under one of `names`.
    /// Those of the recursion's hypotheses that are shown under one of `names`, each with what it is one of.
    /// Under a written motive each case is a match of its own, whose columns are the constructor's fields and dimensions (12.1): its label holds them and not the constructor. `label`, of an `elim`
    /// unfold here, which that is and what to do about it, in words and for the report's `related`.
    /// vouched for: its field may be one that cannot be named here. An implicit argument is printed as it is written, or left out: what is left out is determined by what is printed, but
    /// What a print lists, with what the match knows of its variables. One that the print shows and that the clauses go on to MATCH has no name in the text, and no place for one: "name it on the left"
    /// What a value that is a variable is shown as.
    /// Where `v` is a variable at a cubical subtype, taken out of it (`out_s s`, which a text writes `s`): that subtype.
    /// Where a binder stands in the text's patterns, if at a place.
    /// Where a refusal found the type `ty` with no head form: the definition that it is stuck on, if that is one that does not unfold here, with what to do about it, and the same as data for the
    /// where each live variable stands in the text's patterns ([`names`])
    /// Whether `name`, written bare in a pattern of the declaration at `place`, would not bind a variable: it means an item there (of the module, of what the header brings, of the prelude, of a
    /// Whether a constructor whose name is an operator's is sure to be read in operator form in the declaration's text.
    /// whether antt finds it again also hangs on where the text is pasted.) It goes by the term's structure, and for its variables by what the elaborator finds of the print
    /// Whether the call writes nothing at this column.
    /// Why the stuck value `part` may compute further, as far as its head says (2.3b): with it, where the head is a definition that does not
    /// with as many closing brackets taken in as it lacks, if they follow at once.
    fn stands_at(&self, x: MVar) -> Option<m::Stands> {
    fn token_of(&self, x: PatVar, near: Span) -> Option<crate::token::TokIx> {
    fn with_its_brackets_closed(&self, at: Span) -> Span {
    pub(super) bound_again: Vec<(MVar, MVar)>,
    pub(super) compared: m::ComparedAt,
    pub(super) equations: Vec<(MVar, Val)>,
    pub(super) first: Part,
    pub(super) fn a_label(&self, label: FieldLabel<K>) -> NamedItem {
    pub(super) fn as_the_case_of(
    pub(super) fn as_the_match_knows_them(&self, listed: &ShownMetas) -> ShownMetas {
    pub(super) fn assumes(&mut self, face: Val) -> Cx {
    pub(super) fn call(&self, c: CallAt<K>) -> Box<m::Call> {
    pub(super) fn case_to_write(&self, c: ConRef) -> m::Missing {
    pub(super) fn clause(&self, c: ClauseAt<K>) -> m::Clause {
    pub(super) fn clauses(&self, cs: Vec<ClauseAt<K>>) -> Vec<m::Clause> {
    pub(super) fn closed_by_its_reason(
    pub(super) fn compared(&mut self, differs: Differs<K>, demanded: bool) -> Box<m::ComparedAt> {
    pub(super) fn compared_as_the_text_has_them(
    pub(super) fn compared_of_the_text(
    pub(super) fn compared_with_its_copy(
    pub(super) fn con(&self, c: ConRef) -> NamedItem {
    pub(super) fn con_in_a_pattern(&self, c: ConRef) -> NamedItem {
    pub(super) fn con_in_operator_form(&self, c: ConRef) -> bool {
    pub(super) fn constructor_meant(
    pub(super) fn constructors_of(&mut self, sort: SortRef) -> Vec<NamedItem> {
    pub(super) fn cube(&self, origin: CubeOrigin<K>) -> m::CubeOrigin {
    pub(super) fn derived(&self, wanted: Derived<K>) -> m::Derived {
    pub(super) fn entries(&mut self, es: Vec<WhyEntry<K>>) -> Vec<m::Entry> {
    pub(super) fn entry(&mut self, e: WhyEntry<K>) -> m::Entry {
    pub(super) fn entry_of(&mut self, x: MVar) -> m::Entry {
    pub(super) fn equation(&mut self, e: Equation<K>) -> Box<m::Equation> {
    pub(super) fn field(&self, f: Name) -> NamedItem {
    pub(super) fn field_beside(&mut self, field: WhyEntry<K>, h: PatVar, near: Span) -> m::Entry {
    pub(super) fn first_open_in(
    pub(super) fn function(&self) -> Rc<super::super::Match> {
    pub(super) fn function_named(&self, name: crate::token::TokIx) -> NamedItem {
    pub(super) fn head_kind_of(&mut self, ty: Val) -> m::HeadKind {
    pub(super) fn hypotheses_shown_as<'n>(
    pub(super) fn implicit_fields_of(&self, c: ConRef) -> Vec<NamedItem> {
    pub(super) fn is_a_pretype(&mut self, ty: Val) -> bool {
    pub(super) fn is_read_as_something_else_in_a_pattern(
    pub(super) fn leaves_out(&self, c: &CallAt<K>, column: u32) -> bool {
    pub(super) fn looked_into_in_an_elim(
    pub(super) fn may_compute_by(
    pub(super) fn named_by_its_print(&mut self, value: Val) -> Option<NamedItem> {
    pub(super) fn not_before(&mut self, no: NotBefore<K>) -> Box<m::NotBefore> {
    pub(super) fn opened_and_passed_over(&self) -> Vec<NamedItem> {
    pub(super) fn pat_place(&self, place: PatPlace<K>) -> m::PatPlace {
    pub(super) fn pat_var(&self, x: PatVar, near: Span) -> NamedItem {
    pub(super) fn printed_unlike_source(
    pub(super) fn proofs_shown_as<'n>(
    pub(super) fn quoted(&self, at: Span) -> Quoted {
    pub(super) fn reach_start(&self, start: ReachStart<K>) -> Box<m::ReachStart> {
    pub(super) fn sort(&self, s: SortRef) -> NamedItem {
    pub(super) fn sort_of_the_constructor(&self, c: ConRef) -> Option<SortRef> {
    pub(super) fn spelled(&self, name: Name) -> String {
    pub(super) fn stuck_on(&mut self, head: HeadKind, ty: Val) -> (Reason, Vec<Related>) {
    pub(super) fn subtype_of_the_variable(&mut self, v: Val) -> Option<ShownTerm> {
    pub(super) fn target_place(&self, place: TargetPlace<K>) -> m::TargetPlace {
    pub(super) fn term(&mut self, v: Val) -> ShownTerm {
    pub(super) fn valued(&mut self, t: Typed<Val>) -> m::Valued {
    pub(super) fn values_stuck_on(&mut self, values: [Val; 2]) -> (Reason, Vec<Related>) {
    pub(super) fn variable(&mut self, x: MVar) -> Option<NamedItem> {
    pub(super) fn what_is_left_of_the_type_is_stuck_on(&mut self) -> (Reason, Vec<Related>) {
    pub(super) fn with_its_constructor(&self, label: m::Skeleton) -> m::Skeleton {
    pub(super) fn with_the_equations_proved(&mut self, (a, b): (Val, Val)) -> Option<(Val, Val)> {
    pub(super) fn with_the_texts_tuples(&mut self, values: [Val; 2]) -> ([Val; 2], Vec<AsATuple>) {
    pub(super) here: Cx,
    pub(super) hypotheses: Vec<(MVar, Option<Option<Val>>)>,
    pub(super) judge: &'j mut Judge<'e, 'a, 'g, 'v>,
    pub(super) matched: Vec<(MVar, u32)>,
    pub(super) member: Option<usize>,
    pub(super) not_exact_at: Option<PatPlace<K>>,
    pub(super) opened_arguments: Vec<(u32, NamedItem, bool)>,
    pub(super) second: Part,
    pub(super) shown: ShownMetas,
    pub(super) stands: Vec<(MVar, m::Stands)>,
    pub(super) tuples: Vec<WrittenApart>,
    pub(super) ty: Option<Val>,
    pub(super) unnamed: std::rc::Rc<std::cell::RefCell<Vec<crate::elab::shows::NotInScope>>>,
    pub(super) values: [Val; 2],
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What reads the crate's data back: values into shown terms, declared things and binders into names, spans into places.
/// [`WrittenApart`] as a refusal shows it, in the order of the type's fields ([`Reads::with_the_texts_tuples`]).
/// A comparison of the text's, read back ([`Reads::compared_of_the_text`]): the data; the two sides as parts of a message, the text's first; and what `Elab::noting_what_has_holes` wants.
/// A variable, the names under which the text writes its components (none at a blank), and their labels in a record's pattern.
/// What reads the crate's data back: the judge, and the context in which the refusal was made, which is the one to print in.
impl<'g, 'v> Reads<'_, '_, '_, 'g, 'v> {
pub(super) struct OfTheText {
pub(super) struct Reads<'j, 'e, 'a, 'g, 'v> {
pub(super) type AsATuple = (NamedItem, Vec<Option<NamedItem>>, Option<Vec<NamedItem>>);
pub(super) type WrittenApart = (MVar, Vec<Option<crate::token::TokIx>>, Option<Vec<Name>>);
use super::*;
}
}
}
