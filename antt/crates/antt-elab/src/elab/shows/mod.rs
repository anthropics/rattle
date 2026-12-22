










































































































































































































































































































































































































































































































                                        "not in scope: a nearer `{}` hides it; bind that one under another name",
                                        "not in scope: the function `{f}`, which a nearer `{f}` hides here; give the nearer one another name",
                                        crate::names::shown(&scope.facts(lvl).hint),
                                        f = crate::names::shown(el.text(function.0)),
                                    && (at.is_a_function)(function)
                                    && (w.noted_in.theory()).holds_in(st, at.cx.theory(), shared)
                                    ),
                                    ),
                                    .collect()
                                    .collect();
                                    .map(|l| unwritable.get(l) == Some(&false))
                                    // (what was served for it has read its dimensions through what was assumed there)
                                    earlier: earlier.clone(),
                                    earlier: earlier.clone(),
                                    face: face_shown.clone(),
                                    face: face_shown.clone(),
                                    former: of.clone(),
                                    got: got_shown.clone(),
                                    got: got_shown.clone(),
                                    None => "not in scope".to_string(),
                                    None if is_hidden(scope, lvl) => format!(
                                    reason: reason.clone(),
                                    reason: reason.clone(),
                                    Some(function) => format!(
                                    Some(termmap::shift(terms, s, *value, n - at + under))
                                    terms.add(Tm::Var(antt_terms::syntax::Ix(i.0 + n - *depth))),
                                    unnamed: unnamed(),
                                    unnamed: unnamed(),
                                    waited: Some(waited),
                                    waited: Some(waited),
                                    want: want_shown.clone(),
                                    want: want_shown.clone(),
                                    || matches!(st.m.view(st.peek(w.value)), Form::Rec(..));
                                "not in scope: the induction hypothesis of `{field}`; name it: `({field} → {name})`",
                                "not in scope: what the recursive call on `{field}` gives",
                                "the empty system `[ ]` stands for it and for the clause's patterns after that hypothesis"
                                "the empty system `[ ]` stands for it and for the clause's patterns after that hypothesis, and the clause's `where` block is not checked there"
                                "{name} (which belongs to the `mutual` block of {} and {last}: to name one of them on an `unfolding` line unfolds them all)",
                                &made_for,
                                &|l| c.blank_that_binds(self.seen.terms(), l),
                                (0..names.len())
                                (name, kind_of(st, *v) == LevelKind::Dim)
                                (own.iter().map(|(ix, dimension)| (written(*ix), *dimension)))
                                ),
                                .into()
                                .into()
                                beneath: beneath.clone(),
                                crate::names::written(&name).into_owned()
                                face: face_shown.clone(),
                                face: face_shown.clone(),
                                face: face_shown.clone(),
                                false => unify::Variable::Written(f.1),
                                field = crate::names::shown(&terms.name_str(*field)),
                                field = crate::names::shown(&terms.name_str(*field)),
                                fields.push((at, vec![label, inner], implicit, shown));
                                format!("{} = ", crate::names::written(&terms.name_str(name)));
                                former: of.clone(),
                                function.0 < shared
                                got: got_shown.clone(),
                                got: got_shown.clone(),
                                got: got_shown.clone(),
                                let (implicit, shown) = a_field(st, (of, k), ty);
                                let a_record =
                                let name = show(st, *v, &mut shown).0;
                                let name = terms.name_str(names[names.len() - 1 - ix as usize]);
                                match (el.amb.opaque_fns.iter()).find(|f| f.1.0 as usize == lvl) {
                                None => None,
                                None if level < *depth && *depth < n => Some(
                                OfABoundary::PartsDisagree {
                                OfABoundary::TextDiffersBetweenAlternatives {
                                part,
                                reason: reason.clone(),
                                reason: reason.clone(),
                                reason: reason.clone(),
                                rest.join(", ")
                                Some((value, at)) => {
                                standing
                                standing && (self.of_a_goal || self.env.is_some() && a_record())
                                start: start.clone(),
                                true => unify::Variable::Unwritable(f.1),
                                unnamed: unnamed(),
                                unnamed: unnamed(),
                                unnamed: unnamed(),
                                waited: Some(waited),
                                waited: Some(waited),
                                waited: Some(waited),
                                want: want_shown.clone(),
                                want: want_shown.clone(),
                                want: want_shown.clone(),
                                what: what_meets_it.clone(),
                                }
                                }
                                }
                                }
                               shown: &mut ShownMetas| {
                               ty: Option<Option<Val>>,
                               v: Val,
                            " ({one} beside it is not determined yet either, and may need the same)"
                            "filling in its solved metavariables met a resource limit: {}",
                            "filling in its solved metavariables went past the declaration's step limit — lift the {what} into a definition for `antt nf`"
                            "the type mentions {m}, still undetermined when the declaration ends"
                            "the variable written `{w}`, told apart from {what}",
                            &kept,
                            &taken,
                            &variables,
                            &|_, _| false,
                            (!f.split(" ∧ ").all(holds)).then_some(part)
                            ([*l, *r].into_iter()).any(|t| antt_text::print::occurs(terms, t, ix))
                            (_, earlier) => Box::new(move |waited| {
                            (function.map(|f| MadeFor::AFunction(f.1))).or(c.made_for(l))
                            (in_hand.iter()).any(|f| f.0.0 == l && is_a_variable_of(f, st, &c.cx))
                            (named, head, ty)
                            (shown.not_in_scope).extend(context.not_in_scope_in(
                            (unify::Former::Partial, Some(earlier)) => Box::new(move |waited| {
                            ));
                            ),
                            ),
                            ),
                            ..
                            .collect();
                            .collect();
                            .collect();
                            .collect();
                            .collect::<Vec<_>>();
                            .find(|(at, ..)| at.0 as usize == lvl);
                            .into()
                            .into()
                            .into()
                            .map(|f| match taken.contains(&f.1) {
                            .map(|l| context.names[l as usize].clone())
                            .map(|m| format!("`{}`", m.spelled()))
                            .map(|n| self.seen.terms().name_str(*n).to_string())
                            .map(|q| put(self, st, &written, q))
                            .map(|v| {
                            // (a function in hand has a line only where a nearer binder of its spelling hides it)
                            antt_text::words::in_words(&limit)
                            as_recorded: value.is_none(),
                            at: self.place_of_text(&lines, at),
                            beneath =
                            binder: b,
                            cubical::former_as_data(*former),
                            faces_bear: false,
                            false => left_out += 1,
                            false => WrittenNow::default(),
                            format!(". Until that is determined {cannot_tell}{through}, {nothing}"),
                            format!(". Until then {cannot_tell}{through}, {nothing}"),
                            format!("which waits for {} ", self.described(root)),
                            format!("which waits: {act} "),
                            found_again: Default::default(),
                            head: h,
                            helpers: Default::default(),
                            instances: Vec::new(),
                            job.spec = Err(String::new());
                            kinds: Vec::new(),
                            left: crate::matter::ShownTerm::of(l),
                            left: level(&lhs),
                            let at = st.m.cof_eq(j, *r);
                            let function = (in_hand.iter()).find(|f| f.0 == l && defined(l.0));
                            let holds = |c: &str| c.split_once(" = ").is_some_and(|(l, r)| l == r);
                            let level = (*depth + under).checked_sub(i.0 + 1)?;
                            let named = (name.to_string(), labels.clone(), implicit);
                            let own =
                            let said = show(st, at, &mut ShownMetas::default());
                            let written = |ix: u32| {
                            line.too_large = Some((true, steps));
                            list.push((name, named));
                            match values.get(&level) {
                            named.push(n);
                            names,
                            naming(st, (Some(ty), v), n - 1 - of.0, left).ok()?
                            None => b.hidden = true,
                            None => format!("?ℓ{}", p.0),
                            None => intersected = true,
                            None => name,
                            None => {
                            None => {
                            OfABoundary::DiffersFromTheBoundaryOfItsExtensionType {
                            OfABoundary::DiffersFromTheFacesOfItsSubtype {
                            OfABoundary::TubeDoesNotStartAtTheCap {
                            other_instances: Default::default(),
                            parts: parts.borrow().clone().into(),
                            plain,
                            read_back_to_show_in_steps(&this.k, st, Some(b.ty), e, &[], steps);
                            records: records.clone(),
                            return lost(steps);
                            right: crate::matter::ShownTerm::of(r),
                            right: level(&rhs),
                            said.0.starts_with(&own).then_some(said)
                            self.bound_once(st, kept, (plain, d), false, &record.names.unwritable)?;
                            shown.note_as_recorded(&self.metas, self.seen.terms(), q);
                            shown.printed.push((q, context.clone()));
                            shown_as: shown_as(),
                            ShownTerm::of(&between_part),
                            side.over = None;
                            site: s,
                            Some("put a term in place of the `_`".to_string())
                            Some((_, None, _)) => "not in scope: what the recursion gives at the smaller parts of its argument; the value of a recursive call is read out of it".to_string(),
                            Some((_, Some(field), false)) => format!(
                            Some((_, Some(field), true)) => format!(
                            Some((last, rest)) => format!(
                            Some(_) => {
                            Some(_) => {}
                            Some(format!("write out {}", self.described(root)))
                            Some(it) => b.gives_way = it,
                            Some(it) if b.written || it == b.gives_way => continue,
                            Some(k) if !servers.contains(k) => servers.push(*k),
                            Some(n) => n.to_string(),
                            t
                            telescopes: telescopes.clone(),
                            term,
                            too_large: Default::default(),
                            true => asked.all(at, st),
                            true => {
                            ts,
                            under_a_face: Vec::new(),
                            under_the_faces(at.cx, st, (t, open))
                            unnameable: Default::default(),
                            unwritable: unwritable.clone(),
                            variables: Default::default(),
                            w = crate::names::shown(&w)
                            written: (of_a_boundary.borrow().clone()).unwrap_or_else(|| {
                            written_elsewhere: Default::default(),
                            WrittenAs::Call(_, function) => {
                            WrittenAs::Name(_) | WrittenAs::Term(..) | WrittenAs::InAMark(..) => {
                            WrittenAs::Whole(..) => {
                            }
                            }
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
                            }),
                            }),
                            }),
                            };
                          (context, leading): (u32, u32),
                          beside: &[std::sync::Arc<str>],
                          t: TmId| {
                        " ({} beside it are not determined yet either, and may need the same)",
                        ": it can be unfolded by that name only if `{}` passes it on by a line marked `unfoldable pub`; else use a lemma about it",
                        "delete those binders and write `[ ]` for the body",
                        "delete those patterns and write `[ ]` for the body",
                        "matched by the enclosing `elim {w}`: in a case, write the pattern for the matched value; `elim {w} as (λ ī x. T) [ … ]`, with `T` the type of the `elim`, lets the cases use `{w}` itself; a recursive call may take it unless a case names its hypothesis",
                        "not in scope: what `{action}` gave; to name it, {}",
                        "one empty system `[ ]` stands for everything after that hypothesis",
                        "the empty system `[ ]` stands for it and for the λ's binders after that hypothesis",
                        "the implicit argument {binder} of `{head}` in full,",
                        "the implicit field {field} of constructor `{con}` in full,",
                        "the type mentions ?{n}, which stands for a term that waits (see the note on ?{n})",
                        "which antt accepted after the goal that shows ?{n} was printed: read ?{n} as that term.",
                        "which waits: while a universe level is undetermined {cannot_tell}, {nothing}"
                        "write one `[ ]` for all of it, as in `[ φ ] → [ ]`",
                        && (!live.shown(l) || live.name(l) == fresh.name(l))
                        && match w.written {
                        && of_the_call.iter().all(|l| of_the_value.contains(l))
                        &mut shown.decided,
                        (&over, &written_there),
                        (closing, found)
                        (closing, found)
                        (closing, found)
                        (closing, found)
                        (crate::matter::SideIs::Left.words(), l.as_str()),
                        (crate::matter::SideIs::Right.words(), r.as_str()),
                        (e, &by_name.borrow()),
                        (in_hand.iter()).any(|f| f.0.0 == l && is_a_variable_of(f, st, &c.cx))
                        (parts.clone()).unwrap_or_else(|| [lhs.clone().into(), rhs.clone().into()]);
                        (self.whole_name_said(&path), false),
                        (SideIs::Found, got_part.clone()),
                        (SideIs::Required, want_part.clone()),
                        (Some(l), Some(r)) => told_apart(scope, [l, r], one, other),
                        (spec.names.variables.1).retain(|&(_, t)| !lifts.named_in(ts, &[t]));
                        (String::new(), String::new().into())
                        (writable[below as usize].is_none() && met.insert(below)).then_some(below),
                        )
                        )
                        )),
                        ),
                        ),
                        ),
                        ),
                        );
                        );
                        ..self.hover_place()
                        .chain(functions.iter().map(|f| f.0.0))
                        .collect(),
                        .collect();
                        .collect();
                        .collect();
                        .filter(few)
                        .filter(|(value, _)| small(*value))
                        .filter(|f| is_a_variable_of(f, st, &place.context) && met.insert(f.0))
                        .filter(|l| l.shown)
                        .flat_map(|above| above.these.levels.iter().copied().map(Some)),
                        .flat_map(|l| l.ty.or(l.begins)),
                        .is_some_and(|(lifts, (value, _))| lifts.named_in(ts, &[value])),
                        .iter()
                        .map(String::from)
                        .map(|l| kind_of(st, c.cx.value(st, n - 1 - l)))
                        .map(|t| crate::elab::termmap::shifted(ts, t, open, now.depth - shared));
                        .map(|value| (l, value))
                        .or_else(|| Some(shown()).filter(few));
                        .show_with(&|p| match names.get(p.0 as usize) {
                        .value
                        .zonk_level(l)
                        // (`sides` gives the two as parts whenever they are values and it is asked what they show)
                        // (a block unfolds as a whole: whoever reads of one of its functions reads of all)
                        // (an induction hypothesis that no pattern has named: whose it is, and how to come by it)
                        // (called for the related place that it adds to `places`; the words are the finding's)
                        // (sorted as the words are: two of one name from two blocks are told in the order of what is said of them)
                        // (The binder is named only where this print shows it by its own name. Where it shows `j'`, something else has the name, and the point alone is said.)
                        // (the context it was compared in is gone. An equation that it decided prints
                        // (The variables that the two sides show and no text can write are noted as [`Elab::shown`] notes them. Which of them a nested action gave is not
                        // known here.)
                        // or a disjunction that it gave is still shown)
                        // with one text on both sides: `0 = 0`, `1 = 1`, `i = i`. A cofibration variable
                        0 => String::new(),
                        1 => " (it waits for that through one other term that waits)".to_string(),
                        [(one.0.clone(), &one.1), (other.0.clone(), &other.1)],
                        [*l, *r] = shown_as_variables::spelled_alike(terms, stack, [*l, *r]);
                        [got_term.or(Some(g)), want_term.or(Some(w))]
                        _ => [one, other],
                        _ => break,
                        _ => format!(
                        _ => format!("{}, introduced here", self.described(root)),
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => t,
                        _ => unreachable!("one of the four abstractions"),
                        all.push((l, b));
                        antt_terms::error::Part::Term(shown) => Some(shown.term()),
                        antt_terms::store::Resource::Steps => format!(
                        as_recorded: filled.is_none(),
                        at: boundary.len(),
                        at: self.place_of_text(&lines, at),
                        b.gives_way |= old.gives_way;
                        b.hidden = old.hidden;
                        binder = binder.shown(),
                        binder: self.named_implicit(binder),
                        body = cod;
                        body = put;
                        body,
                        bound.push(super::Bound {
                        compared.clone(),
                        con = crate::names::shown(&con)
                        constructor: self.named_bare(con, None),
                        ContextNames {
                        continue;
                        continue;
                        continue;
                        could_unfold.push(d);
                        could_unfold.push(d);
                        crate::evacuate::Handles::each_handle(over, &mut |t| roots.push(*t));
                        crate::matter::Outstanding::HowToNameWhatAnActionGave,
                        crate::matter::Outstanding::WhatAMetavariableStandsFor,
                        crate::scope::how_to_name_what_it_gave(&name, action)
                        crate::scope::how_to_name_what_it_gave(&one.name, action).into(),
                        cx.blank_that_binds(self.terms(), l)
                        cx.blank_that_binds(self.terms(), l)
                        decided_by: self.what_decides(open),
                        deeper: (kinds, c.forms(self)),
                        depth: &mut u32| {
                        dimension: *dimension,
                        error::beneath_unwritten(&binders, &mut places);
                        false,
                        false,
                        false,
                        false,
                        field = field.shown(),
                        field: self.named_implicit(field),
                        for part in &quoted {
                        for q in [ql, qr].into_iter().flatten() {
                        format!(
                        format!(
                        format!("another `{w}` in scope here", w = crate::names::shown(&w))
                        format!("the global `{w}`", w = crate::names::shown(&w))
                        format!("Type ({l})")
                        format!("Type {l}")
                        guest: c.guest(),
                        head = crate::names::shown(&head)
                        head: self.named_bare(head, None),
                        hidden_by_a_nearer: *hidden_by_a_nearer,
                        if !list.iter().any(|(other, _)| *other == name) {
                        if !named.contains(&n) {
                        if as_noted {
                        if crate::elab::shows::matches_sem::a_records_pattern_is_at(self, at) =>
                        if let Some(side) = &mut job.side {
                        if mixed {
                        if own.iter().any(|(ix, _)| stands(*ix)) {
                        in_the_header: self.metas.entry(root).made_in.header,
                        instance: name.instance,
                        kept: &mut [&mut TmId],
                        left_out += 1;
                        legend.whose.into(),
                        let (of, start) = (
                        let asked = WrittenHere::default();
                        let beneath = beneath_as_data(&binders);
                        let binders: Vec<(String, bool)> = (about.unwritten.iter())
                        let block = self.block_as_data(d);
                        let defined = |l: u32| {
                        let earlier = unless_given(&between, between_part);
                        let face = unless_given(&face, face_part);
                        let face_shown = face.as_ref().map(ShownTerm::of);
                        let found = along(st, (head, o.value.2), labels);
                        let found: Found<'_> = Box::new(move |waited| {
                        let found: Found<'_> = Box::new(move |waited| {
                        let found: Found<'_> = Box::new(move |waited| {
                        let found: Found<'_> = match (former, earlier.as_ref().map(ShownTerm::of)) {
                        let hidden = (shown.iter().zip(&functions)).filter(|(as_, f)| **as_ != f.1);
                        let hypotheses: Vec<String> = (c.unnamed_hypotheses().into_iter())
                        let key = match ticked.split_last() {
                        let list = barred.entry(module).or_default();
                        let made_for = |l: Lvl| {
                        let may = self.shut_among(cx, &shut).1.into_iter();
                        let mut b = self.scope.facts(l);
                        let mut b = Self::facts(cx, st, el, l as u32, written.map(|w| w.0), None);
                        let mut taken: Vec<Name> = names.clone();
                        let n = scope.name(l.0 as usize).to_string();
                        let named = binder.and_then(|(j, name)| {
                        let names = (names.iter())
                        let names = c.names(st, terms, &defined, &kept);
                        let of = cubical::former_as_data(*former);
                        let own = c.conversions_own(st);
                        let point = show(st, *r, &mut shown);
                        let read =
                        let record = st.through_solutions(whole).v;
                        let shown = unify::named_as_the_text_does(
                        let shut = self.shut_in_terms(c.cx.theory(), &shown_terms, |_| true);
                        let Some(t) = read else {
                        let stack = self.seen.stack();
                        let stands = |ix: u32| {
                        let steps = granted();
                        let t = read_back_to_show_in(at.cx, st, None, v, &[])?;
                        let term =
                        let terms = self.seen.terms();
                        let ticked: Vec<String> = (block.iter())
                        let unless_given = |f: &str, part: Part| -> Option<Part> {
                        let variables: Vec<unify::Variable> = (functions.iter())
                        let what_meets_it = Box::new(what_meets_a_boundary(what));
                        let whose = (self.display.hypotheses_of.iter().rev())
                        level: crate::matter::ShownLevel::as_printed(shown_level(level)),
                        lines: &mut [Line],
                        many.join(", ")
                        match asked.may_stand_in(at, st, &named) {
                        match block {
                        match fields.len() < MOST_FIELDS && st.steps() < spent_at {
                        match gives_way {
                        match on_behalf {
                        match whose {
                        matches!(made, Some(MadeFor::ASection)).then_some(*name)
                        matches!(st.m.view(record), Form::Rec(..)).then_some(())?;
                        meta::Origin::Hole { .. } => "this hole".to_string(),
                        meta::Origin::Hole { .. } => Some("fill the hole".to_string()),
                        meta::Origin::Implicit {
                        meta::Origin::Implicit { .. } => {
                        meta::Origin::Placeholder { .. } => "this `_`".to_string(),
                        meta::Origin::Placeholder { .. } => {
                        meta::Origin::Projected { from, .. }
                        n = self.metas.number(g)
                        n = self.metas.number(r.id)
                        n => format!(" (it waits for that through {n} other terms that wait)"),
                        N::Cofibrations => Sortless::Cofibrations,
                        N::Interval => Sortless::Interval,
                        N::Pretype => Sortless::Pretype,
                        N::Proofs => Sortless::Proofs,
                        name: name.name.to_string(),
                        name: self.named_so(name, None),
                        named.extend(levels.get(l as usize))
                        named.unwrap_or(point)
                        names.extend(shown);
                        names.push(n);
                        None
                        None => !old.written,
                        None => (
                        None => crate::message::words(NOT_SHOWN),
                        None => crate::message::words(NOT_SHOWN),
                        None => NOT_SHOWN.to_string(),
                        None => SidesThatWaited::Levels {
                        None => Some(st.quote_cof(c.cx.q(), v)),
                        None,
                        of: crate::matter::MetaName::shown_as(m),
                        opened.extend(found.map(|(implicit, ty)| {
                        over = levels;
                        pair: pair.clone(),
                        pair: pair.clone(),
                        parents.push(fields.len() - 1);
                        passed.push(label);
                        plain,
                        printed: std::mem::take(&mut pair_metas.printed),
                        quoted = Some([lhs, rhs]);
                        quoted,
                        read_back_a_graph_to_show(k, st, ty, &[], (None, lets), most)
                        read_back_to_show_in(&c.cx, st, sides_ty, v, &[])
                        reason: reason.clone(),
                        reason: reason.clone(),
                        records.push(antt_text::copy::record_head(ts, domain));
                        Remedy::IfPassedOn { by },
                        return (NOT_SHOWN.to_string(), None);
                        return false;
                        return Some(at.tidied.map_or(t, |tidied| tidied(st, t)));
                        return Some(t);
                        self.assign(l, b);
                        self.bound_once(st, kept, (plain, depth), true, &record.names.unwritable)?;
                        self.hover_text(again.scope(), (e.depth, ty), (at_sight, Some(&reader)));
                        self.lets.pop();
                        self.metas.level_meta_legend(*p).name.to_string()
                        self.metas.level_meta_legend(*p).name.to_string()
                        self.module_said(&module)
                        self.module_said(&module),
                        self.same_lets = self.same_lets.min(self.lets.len());
                        self.seen.terms(),
                        shown.decided.push(*m);
                        shown.note_level(&self.metas, level);
                        shown.note_level(&self.metas, lhs);
                        shown.note_level(&self.metas, rhs);
                        shown.note_solutions(&self.metas);
                        shown.to_string(),
                        shown.unnamed_hyps.extend(hypotheses.into());
                        shown_as: shown_as(),
                        shown_as: shown_as(),
                        shown_as: shown_as(),
                        shown_as: shown_as().of_an_instance(one.instance),
                        shut.push((key, Shut { named, block }));
                        site: origin.site(),
                        Some(&module),
                        Some((legible_as(this, st, t, InARecord::ValueOf(lvl)), n))
                        Some((name, _)) => old.written && old.hint == terms.name_str(name),
                        Some((of, fields)) if !fields.is_empty() && el.metas.anything_open() => {
                        Some((term, d))
                        Some([l, r]) => SidesThatWaited::Values {
                        Some(act) => (
                        Some(crate::elab::termmap::shifted(ts, t, 0, depth - under.0))
                        Some(format!(
                        Some(q) => printed(scope, q),
                        Some(q) => quoted_part(scope, q, full),
                        Some(term) => quoted_part(names, term, false),
                        Some(ty) => read_back_to_show_in(&c.cx, st, ty, v, &[]),
                        spec.opened.push(name);
                        stands(&above.noted_in) && (at.is_a_function)(above.these.function())
                        symbols,
                        taken.extend(beside.iter().map(|name| ts.name(name)));
                        telescopes.extend(functions.iter().map(|f| f.3.clone()));
                        term,
                        termmap::map_vars(terms, s, **t, 0, &mut |s, under, i| {
                        then,
                        through,
                        Tm::CLam(x, _) => Tm::CLam(x, t),
                        Tm::ILam(x, _) => Tm::ILam(x, t),
                        Tm::Lam(_, body) => Some(body),
                        Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under) => Some(under),
                        Tm::Lam(x, _) => Tm::Lam(x, t),
                        Tm::LamP(phi, _) => Tm::LamP(phi, t),
                        to_come.push((part, ty));
                        to_list.extend(line_of[l as usize]);
                        true,
                        ts,
                        ts,
                        ts,
                        ty = st.field_type(ty, record, label)?;
                        under_a_face,
                        under_a_face,
                        under_a_face,
                        undetermined: self.undetermined_as_data(g),
                        unlisted |= !is_told(l);
                        Unnamed::LeftToARest {
                        unreachable!("`sides` says so of no other problem")
                        unwritable.extend(hidden.map(|(shown_as, _)| *shown_as));
                        value: *value,
                        values: [*lhs, *rhs],
                        Vec::from_iter(may.filter_map(|d| Some(self.def_read(d)?.name.to_string())))
                        w = crate::names::shown(&w)
                        waited,
                        waited,
                        what: there,
                        what_no_text_can_write(st, *value),
                        what_no_text_can_write(st, call),
                        which: self.open(m),
                        which: self.open_by_its_own_origin(m),
                        whole = st.proj(record, label);
                        with_a_line.push((named, line));
                        writable,
                        written: self.named_as_shown(&crate::names::shown(written)),
                        | meta::Origin::Refined { from, .. } => root = *from,
                        || !reach.is_an_unnamed_hypothesis(Lvl(v.level)))
                        || (text == first.ty && names_in(noted, &e.reach) == first.names),
                        || cut.is_some()
                        || is_long(&first.ty, &text)
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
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
                        } if (h, s) == (head, site) && b != binder => Some(b.shown()),
                        })
                        }));
                        });
                        });
                        });
                        });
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
                     c: &unify::Constraint,
                     shown: Option<&mut ShownMetas>|
                     st: &mut Reader<'_, '_>,
                    "`{con}` is short of arguments: write its λ where its data type is known, or state its function type with no blank",
                    "for the block's own parameter write the bare name `{con}`, for another bind the term with a typed `let`"
                    "it".to_string()
                    "it".to_string()
                    "remove the tube, or correct its cofibration",
                    "that argument".to_string()
                    "that field".to_string()
                    "the face is read without the tube",
                    "the second printing's text or names drifted from the first's: {text:?}, first {:?}",
                    "the type expected here has a hypothesis `[φ]`; after it this operator section stands under `φ`, a hypothesis",
                    "this is expected at a partial type `[φ] → …`, so it stands under `φ`, a hypothesis",
                    "this part of a V form stands under `r = 0`, where `r` is the form's dimension, a face",
                    "this tube in a constructor's face has a cofibration",
                    "write `[ ]` instead, or, if this is the body of a tube or of a system's component, delete that tube or component",
                    "write a λ instead of the section, with `[ ]` for its body from that hypothesis on",
                    && !crate::report::marks_in(&text.glued).folded
                    && !cx.display.matched.has(Lvl(*l))
                    && !head.contains(['@', '‹', '(', ' '])
                    && !head.starts_with('?')
                    && !is_a_function_in_hand(l)
                    && !labels.first().is_some_and(lent);
                    && !made.reach.is_an_unnamed_hypothesis(Lvl(at))
                    && !no_line
                    && !records.iter().any(|it| it.variable == entry.name)
                    && !self.is_shown_as_a_part(Lvl(lvl))
                    && !self.is_written_whole(st, el, read) =>
                    && !self.metas.holds_any_metavariable(ts, *ty)
                    && !stands_for_a_function(lvl)
                    && !std::mem::replace(seen, true)
                    && !text.glued.contains(antt_text::show::NOT_REACHED)
                    && !text.glued.ends_with(antt_text::print::CUT_MARKER)
                    && (matches!(v.made_for, Some(MadeFor::AHypothesis(..)))
                    && (variable || !el.seen.is_no_value_before_a_dot(&here, first))
                    && could_reduce(terms, ty, n, &is_a_let)
                    && crate::report::line_on_a_forms_constant(&text.glued).is_none())
                    && found.insert(l, definition).is_none()
                    && has_the_type(st, typed)
                    && label.kind == K::Name
                    && let Some((named, lets)) = self.by_the_lets_at_a_blank(
                    && let Some(at) = e.place_that_holds(&shown)
                    && let Some(place) = &made.written
                    && let Some(seen) = mentioned.get_mut(l as usize)
                    && let Some(through) = read_back_to_show_in(&c.cx, st, None, v, kept)
                    && names_a_variable(ts, value, depth)
                    && one.its_defined_names_stand(at, st, (call, *shared))
                    && over.len() == names.len()
                    && printed.iter().filter(alike).count() > 1)
                    && self.text(TokIx(tok.0 - 2)) == name
                    && self.written.private_part(Lvl(lvl)).is_none(),
                    && std::ptr::eq(*of, metas.root_of(e))
                    &later.printed,
                    &names[..],
                    &records[..],
                    &telescopes[..],
                    &written_there[..],
                    (
                    (
                    ("which is refused: the error in it says why.".to_string(), None)
                    (*at, (name, [told(v, *at), written]))
                    (0..binders).try_fold(body, |body, _| match ts.get(body) {
                    (0..open).try_fold(tidied(st, bound), |t, _| match ts.get(t) {
                    (0..variables).try_fold(head, |f, k| Some(ts.add(Tm::App(f, var(k)?))))?;
                    (_, None) => (hint, [false; 2]),
                    (_, None) => unify::Variable::AsItIs(hint),
                    (_, Some(known)) => *known,
                    (_, Some(None)) => unify::Variable::Unwritable(hint),
                    (_, Some(Some((name, _)))) => unify::Variable::Written(*name),
                    (CK::Level, shown_level(lhs), shown_level(rhs), None)
                    (CK::Universe, self.metas.shown(*meta), universe, None)
                    (CK::Value, l, r, Some(quoted))
                    (crate::elab::termmap::shifted(ts, value, 0, n - over), l)
                    (head, n) = (f, n + 1);
                    (hypotheses.iter())
                    (known.entry(at.0)).or_insert_with(|| self.fields_of(st, el, at, (true, true)));
                    (meta::MadeAt::A_PROOF, _) => (proofs.next().unwrap_or(hint), [false; 2]),
                    (meta::MadeAt::A_PROOF, _) => unify::Variable::Nameless,
                    (None, None) => Unnamed::Variable {
                    (None, None) if one.dimension => Unnamed::Dimension {
                    (None, Some((written, hidden_by_a_nearer))) => Unnamed::WrittenElsewhere {
                    (place.written).opened_in(ts, &spec.lets, (zonked, spec.depth));
                    (s, Some(q))
                    (said, Some(place))
                    (self.metas).decided_placeholders_in(
                    (self.seen).by_a_line_that_passes(&self.place(), (d, whole), passes)
                    (self.whole_name_said(&path), remedy)
                    (shared == w.noted_in.lvl().0) == standing
                    (shown.to_string(), None, true)
                    (Some(at), _)
                    (Some(at), _) => Unnamed::BoundAsABlank {
                    (spent.get() < self.seen.max_steps() / 16).then_some(())?;
                    (text, part)
                    (true, Some(call)) => (*c, *call),
                    )
                    )
                    )
                    )
                    )
                    )
                    )),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    );
                    );
                    );
                    );
                    ..
                    ..crate::report::ConstraintRef::new(kind, lhs, rhs, c.site, stuck)
                    ..Default::default()
                    ..root.clone()
                    .and_then(|(plain, d)| {
                    .as_a_beginning()
                    .collect(),
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .decided_placeholders_in(self.terms(), through, &mut found.decided);
                    .filter(|&k| self.metas.is_open(k))
                    .filter(|above| {
                    .filter(|name| among(&unwritable, name))
                    .filter(|r| r.nparams() == binders)
                    .filter_map(|(made, name)| {
                    .filter_map(|k| match whole(k) {
                    .filter_map(|part| match part {
                    .find(|f| f.1.0 == one.level)
                    .find(|plan| *plan.name == *it.name)
                    .flat_map(|made| at.iter().map(move |at| made.reach.made_for(Lvl(*at))))
                    .into()
                    .into()
                    .into(),
                    .map(antt_terms::syntax::MetaId)
                    .map(|(t, _)| t)
                    .map(|_| ("(", false)),
                    .map(|f| self.name(f.0)),
                    .map(|m| self.named_bare(m, Some(&format!("{home}{m}"))))
                    .map(|plan| plan.entry);
                    .map(|r| ts.add(Tm::RecTy(r.fields))),
                    .next_if_eq(&(tok.span.start, "("))
                    .ok()
                    .or(on.first())
                    .or(value);
                    .partition(|name| among(&sections_places, name));
                    .take(MOST_LEAVES_ASKED)
                    .then(|| format!("({})", crate::names::written(head)))
                    .then(|| ts.add(Tm::Var(antt_terms::syntax::Ix(depth + under - 1 - l.0))))
                    .unwrap_or(&m);
                    .unwrap_or_else(|| crate::names::written(&o.head).into_owned()),
                    .zip(&names)
                    // (`meta` itself is solved, and a failed universe obligation's reason always
                    // (a binder below the scope's depth: no context is built that way; were it,
                    // (a clipped text may end before the name)
                    // (a field is read by itself: the rest of its record may hold a hole)
                    // (a kernel context shallower than the lineage before it: none is built)
                    // (a name's value is read where it was defined: under a face that was assumed since, it may tell less of its type)
                    // (a named block keeps it, so no line can name it)
                    // (a nearer parent of this name is what the name means)
                    // (a typed parameter's annotation, which is kept under its λ)
                    // (a variable's type only lets a face fire: one that names such a constant is left out)
                    // (after the cut: a solution's open ones are named by the clause, not the text)
                    // (another front end's names are not lexed. The note at the place has always left their control characters
                    // (apart from an item of that exact name, or from something else that holds the name, a level
                    // (each once: a function whose clauses were read twice is listed twice)
                    // (never observed: only waiting constraints are described)
                    // (no pattern passes it over: "name it on the left" would be false advice)
                    // (nor does it cost a side its job, below)
                    // (nor the other side, beside one that stays as it is quoted: what is asked for would then be sought in head forms, over that side's context)
                    // (of a text the printer cut, only what is printed goes into the legend)
                    // (printed as recorded below: the legend lists the level metavariables as
                    // (the further binders are put beneath the place's own, and bound while the term is tidied there)
                    // (the newest slot of a spelling is the one that counts)
                    // (the sentence up to the place, and from it on)
                    // (they were alike, and are not: the fuller prints were taken)
                    // (two levels are no terms: each goes as its text)
                    // (what stands there, in the words of the note that will stand there)
                    // (what the type SHOWS is the term's metavariable, not what that waits for)
                    // out, and the note at the term has not: kept so, that no printed byte moves)
                    // parameter; asked through the recorder like the scope's own questions, crate::incr)
                    // printed, one solved to a compound level with what it was solved to)
                    // says whose it is: only the level is noted)
                    // start over from the facts rather than leave stale checkpoints behind)
                    // what the user can DO, where there is such a thing
                    [
                    [
                    [] => String::new(),
                    [crate::matter::SideIs::Left, crate::matter::SideIs::Right],
                    [InARecord::Type, InARecord::ValueOf(line.level)].map(|is| (of, is));
                    [None, None] => Some([about.got, about.want].map(|v| {
                    [one] => edit(*one).or_else(|| edit(root)),
                    [one] => {
                    ],
                    ],
                    _ => (*c, *value),
                    _ => [got, want],
                    _ => [got_term, want_term],
                    _ => break,
                    _ => break,
                    _ => edit(root),
                    _ => None,
                    _ => None,
                    _ => return st.head_variable(value).map(|level| level.0),
                    _ => {}
                    a_part: false,
                    a_part_of: (origin.refined_from.or(origin.of_the_hole)).map(|of| self.open(of)),
                    action: self.quoted_as_kept(action),
                    after_arguments: *after_fields,
                    against,
                    against,
                    all.map(|((&x, &ty), k)| (name(x), part(ty, k))),
                    anonymous: l.named_if_mentioned,
                    antt_text::copy::Position::Explicit => None,
                    antt_text::copy::Position::Implicit { name, .. } => Some(ImplicitBinder {
                    antt_text::copy::record_head(terms, ty) == Some(head)
                    antt_text::show::is_lent_behind(el.lent_behind(&head), &head, label)
                    argument,
                    as_data
                    as_data: None,
                    as_recorded: filled.is_none(),
                    as_recorded: goal.is_none(),
                    as_written.as_deref(),
                    assumed: assumed.clone(),
                    at,
                    at,
                    at,
                    at: origin.site(),
                    at_a_limit = true;
                    at_sight,
                    b.applied_only = matches!(ev, LinEv::AppliedOnly(..));
                    b.gives_way = true;
                    b.shadows.push((old.hint, old.age));
                    b.shadows.retain(|(s, _)| *s != old.hint);
                    b.telescope = telescope.clone();
                    beside.retain(|name| !lets.iter().any(|it| ts.name_str(*it) == *name));
                    binder,
                    body
                    body = named;
                    both => (got == want).then_some(both),
                    bound.push(super::Bound {
                    bound: Vec::new(),
                    Box::new(Beneath(binders.iter().map(one).collect()))
                    break (Tele::of(app.whole), Some(id));
                    break;
                    break;
                    break;
                    break;
                    break;
                    break;
                    by,
                    by_name.replace(names);
                    by_name.take();
                    can_be_named,
                    Compared::Values,
                    con = crate::names::shown(&con)
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    copier.term_under(names, floor, hidden, written, t)
                    could_unfold.push(d);
                    crate::elab::termmap::shifted(ts, pair.value, 0, 2 * n),
                    crate::elab::termmap::shifted(ts, part, 0, depth - l),
                    crate::elab::termmap::shifted(ts, written, 0, depth - over + bound)
                    crate::evacuate::Handles::each_handle(spec, &mut |t| roots.push(*t));
                    crate::matter::Compared::Sides,
                    crate::matter::Compared::Sides.words(),
                    crate::matter::type_mismatch::Finding::ComparisonFailedAfterWaiting {
                    cx,
                    cx.postponed.hovers.borrow_mut().insert(n, cx.k.clone());
                    cx.put(self, st, &written, false, ((depth + k) as u32, t)),
                    cx.show_goal(st, el, Some(both), &[], span)
                    data: DataId(id(d.0)),
                    debug_assert!(false, "a Bind step below the live scope's depth");
                    debug_assert!(false, "a Kernel step shallower than the live scope");
                    debug_assert!(false, "a lineage longer than its context");
                    decided_by: self.undetermined_level_as_data(p).1,
                    decided_in(st, &c, *lhs, pair_metas);
                    decided_in(st, &c, *rhs, pair_metas);
                    decided_in(st, &c, about.got, &mut shown);
                    decided_in(st, &c, about.want, &mut shown);
                    Deciding::Finished(Box::new(first))
                    defined: l.value.is_some() || self.definition_at(st, level).is_some(),
                    definition: None,
                    depth += 1;
                    depth,
                    derived::free_levels(terms, **t, *depth, &mut |l| named.push(l));
                    derived::free_levels(ts, body, arity, &mut |l| {
                    describe: self.describes(origin),
                    differ: true,
                    display,
                    edit,
                    el.bound_once(st, once, (graph, n), true, &unwritable)
                    el.note_reads(st);
                    el.record_read(id);
                    empty,
                    empty,
                    empty,
                    empty,
                    faces: Vec::new(),
                    faces_against: None,
                    false => bound(st).filter(|t| this.is_written_whole(st, el, *t)),
                    false => opened_left_out += 1,
                    false,
                    false,
                    family: *family,
                    family: *family,
                    field: field.map(|field| self.named_bare(&self.terms().name_str(field), None)),
                    fields.push((at, vec![label], implicit, shown));
                    fields: Vec::new(),
                    first.cut.is_some()
                    first.span,
                    first.ty
                    for (_, on_behalf) in self.narrowed_as_told.iter().filter(|it| it.0 == root) {
                    for (inner, ty, k) in beneath {
                    for job in jobs {
                    for label in labels {
                    Form::Rec(_, parts) | Form::Con(_, parts) if !parts.is_empty() => parts.get(0),
                    format!(
                    format!(
                    format!(
                    format!(
                    found.keep_printed(&self.metas.numbers(), &text.print(), |p| {
                    found.printed.push((t, names.clone()));
                    found.push(w.clone());
                    found.unnamed_hyps = named.into();
                    found: match found {
                    fresh.push(l);
                    from: if open { pieces.to_vec() } else { Vec::new() },
                    function: self.named_bare(&self.terms().name_str(name), None),
                    g.decides.push(blank.clone());
                    goal: Some(zonked),
                    had => all[had] = it,
                    has,
                    has_its_lines &= is_told(l)
                    head,
                    heads.push((&o.head, self.opened_head(st, el, o)));
                    held_a_form: (self.unfolds.as_ref().zip(line.value))
                    here.keep_printed(&self.metas.numbers(), &s, |p| {
                    here.note_as_recorded(&self.metas, self.seen.terms(), q);
                    here.note_solutions(&self.metas);
                    hint: NotYet::of(Outstanding::WhatMakesItAPretype, (*hint).into()),
                    holed = holed.then(self.shut_here((cx, c.cx.theory()), &shown_terms, false));
                    holed.push((name, item));
                    holed: holed.into_reason().0,
                    if !old.applied_only && !same {
                    if !shown.decided.contains(m) {
                    if !spec.opened.iter().any(|it| it.1 == name.1) {
                    if !std::mem::replace(&mut mentioned[l as usize], true) {
                    if c.cx.assumes_as(&cx.k) =>
                    if covered {
                    if fields.len() >= MOST_FIELDS || st.steps() >= spent_at {
                    if is_parent {
                    if is_parent {
                    if job.side.is_some() {
                    if kind != CK::Level {
                    if l < self.scope.depth() {
                    if let (Some(_), [(l, _), (r, _)]) = (&parts, &pair_metas.printed[..]) {
                    if let (Some(l), Some(r)) = (&mut ql, &mut qr) {
                    if let (Some(shown), Some(context)) = (shown.as_deref_mut(), &context) {
                    if let Some((shown, context)) = shown.zip(context) {
                    if let Some(over) = &mut side.over {
                    if let Some(shown) = shown {
                    if let Some(shown) = shown {
                    if open == 0 && !matches!(one.written, WrittenAs::Whole(..)) {
                    if put != plain {
                    if shown.contains(&l.0) {
                    if st.var_lvl(e) == Some(Lvl(lvl)) {
                    if_mentioned: l.if_mentioned,
                    in_a_signature: self.signature_state.is_none(),
                    in_front = Some((Compared::Sides, [(SideIs::Left, l), (SideIs::Right, r)]));
                    in_scope: reachable,
                    in_scope: true,
                    in_scope[l] && writable[l].is_some() && line.kind == EntryKind::Term
                    info: self.info.len(),
                    instead,
                    instead,
                    intersected,
                    introduced_at: legend.site,
                    is,
                    is_around_the_part: None,
                    job.side.iter_mut().for_each(|side| side.told_beside = true);
                    job.spec = Err("antt can't compute a term that contains an `unfold … in` of its own declaration. Choose the term after `in`".to_string());
                    job.spec = Err("it mentions the constant that an `unfold … in` of this declaration stands for, and antt computes normal forms after the declaration's task, when that constant is no longer in view".to_string());
                    job.spec = Err(match limit.resource {
                    jobs.extend(self.jobs_for_the_goal_around(&goals, st, at));
                    jobs.push(job);
                    jobs.push(self.job_for_a_part(&cx, st, (ty, at), (String::new(), 0, at)));
                    k,
                    k,
                    KCxt::empty(),
                    kept.iter().map(one).collect::<Vec<TmId>>()
                    kept.remove(0);
                    kind: EntryKind::Def,
                    kind: EntryKind::Term,
                    later.values,
                    left_out += 1;
                    left_out,
                    lent: (el.lent_behind(scope.name(lvl as usize)))
                    let (implicit, shown) = a_field(st, (id, k), ty);
                    let (index, labels) = path_from_a_variable(ts, written)?;
                    let (l, name, value) = slot?;
                    let (of, beneath) = self.fields_of(st, el, (part, ty), (known, false));
                    let (of_the_value, of_the_call) = (
                    let (one, other) = (side(ql), side(qr));
                    let (said, then) = match act {
                    let (spent, began) = (&self.types_read_for_hovers, st.steps());
                    let (syntax, text) = (antt_text::show::Syntax::Surface, part.print());
                    let (text, term) = show_at(st, None, v, shown);
                    let [l, r] =
                    let [l, r] = match (ql, qr) {
                    let [mut ql, mut qr] = [ql, qr].map(|q| q.map(|q| put(el, st, &written, q)));
                    let act = match origin {
                    let alike = one == other;
                    let as_data = match &parts {
                    let at = (place, levels);
                    let at = made.at.get(l as usize);
                    let b = self.scope.facts(lvl);
                    let body = self.seen.def_body_read(d)?.term()?;
                    let both = [value, call]
                    let bound = (0..open).fold(t, |t, _| ts.add(Tm::Lam(ts.name("_"), t)));
                    let by = crate::matter::NamedItem::made(
                    let context = shown.is_some().then(|| {
                    let covered = passed.contains(&label);
                    let defined = |l: u32| {
                    let e = this.k.value(st, i);
                    let exact = el.seen.name_taken(&w) || own_item_named(el.seen, &w);
                    let few = |it: &Vec<String>| (1..=TRIED_AT_MOST).contains(&it.len());
                    let filled = self.zonk_at_the_end(st, None, t);
                    let first = told[0].0.clone();
                    let full = alike && l != r;
                    let function = Tm::Var(antt_terms::syntax::Ix(n - 1 - f.1.0));
                    let functions: Vec<_> = (in_hand.iter())
                    let head = Box::new(error::HeadOf { shown, call: None });
                    let here = |t| {
                    let hinted = failure.message.advised_to_unfold();
                    let hinted = Vec::from_iter(hinted.into_iter().map(str::to_string));
                    let is = InARecord::ValueOf(l);
                    let is_a_call = matches!(one.written, WrittenAs::Call(..));
                    let is_parent = id.is_some_and(|id| el.seen.looks_through(id, k, None));
                    let kinds = (0..n)
                    let known = self.names_a_record(st, el, ty).is_some();
                    let l = *l as usize;
                    let l = lvl.0 as usize;
                    let l = shown_level(level);
                    let left = spent_at.saturating_sub(st.steps());
                    let left = until.checked_sub(st.steps())?;
                    let level = |l: &str| crate::matter::ShownLevel::as_printed(l.to_string());
                    let levels = self.metas.level_names(&self.level_names);
                    let levels: Vec<u32> = (at.iter().copied())
                    let line = root.cof(st, line);
                    let mixed = (jobs.iter().filter_map(|job| job.side.as_ref())).any(|s| s.open);
                    let more = functions.len() as u32;
                    let more = Some(hinted)
                    let most = shown_as_variables::MOST_NODES_OF_A_TYPE;
                    let mut b = self.scope.facts(l);
                    let mut b = self.scope.facts(l);
                    let mut here = ShownMetas::default();
                    let mut met: Set<Lvl> = Set::default();
                    let mut named = Vec::new();
                    let mut names = antt_text::show::variables_shown(syntax, term);
                    let mut shown = shown;
                    let mut ty = at.cx.lookup(st, index.0)?.ty;
                    let mut whole = st.m.at_index(env, index.0);
                    let n = c.cx.lvl().0;
                    let n = self.printed_early.len() as u32;
                    let names = c.names(st, terms, &defined, &kept);
                    let of = (nth, &spec.names);
                    let old = self.scope.facts(l);
                    let once = &mut blanks_bound_once::Kept::over(terms);
                    let one = |(name, dimension): &(String, bool)| UnwrittenBinder {
                    let one = |t: &&mut TmId| {
                    let origin = &self.metas.entry(root).origin;
                    let pair = now.note(ts, [value, written], open, is_a_call);
                    let part = terms.add(Tm::Proj(x, label));
                    let part: Part = match term {
                    let place = crate::report::WaitedFor {
                    let place = Place {
                    let plain = termmap::shift_a_graph(ts, uncounted, body, more);
                    let put = written.put((ts, self.seen.stack()), levels.len() as u32, plain);
                    let q = put(self, st, &written, q);
                    let ql = read_back_to_show_in(&c.cx, st, *ty, *lhs, &[]);
                    let qr = read_back_to_show_in(&c.cx, st, *ty, *rhs, &[]);
                    let quoted = [ql, qr].map(|q| match q {
                    let read = match ty {
                    let reader = read_again::ReadsAgain::new((self.seen, &readings), around, at);
                    let records = c.records(st, &self.metas, terms);
                    let remedy = format!(
                    let s = printed(names, q);
                    let same = match written {
                    let scope = (&names[..], &records[..], &telescopes[..], &unwritable[..]);
                    let shown = functions.iter().copied();
                    let shown = || {
                    let side = |q: Option<TmId>| match q {
                    let Some(q) = read else {
                    let Some(shared) = w.shares(st, at.cx) else {
                    let Some(tidied) = at.tidied else {
                    let sort = &seen.data_read(s.data)?.sorts[s.sort as usize];
                    let symbols = there.symbols.clone();
                    let t = at.metas.zonk_to_show_what_the_kernel_shows(ts, t);
                    let t = crate::elab::termmap::shifted(ts, t, open, depth - shared);
                    let t = el.with_patterns_folded(&self.k, st, t);
                    let t = match path_from_a_variable(terms, t) {
                    let t = naming(st, (Some(ty), v), l, left).ok()?;
                    let t = read_back_to_show_in(&one.noted_in, st, None, v, &[])?;
                    let telescopes = telescopes_in(&in_hand, st, &c.cx);
                    let term =
                    let terms = self.seen.terms();
                    let there = match origin {
                    let there: String = there.chars().filter(|c| !c.is_control()).collect();
                    let through = match through {
                    let ty = (k.infer(st, r).ok()).and_then(|ty| {
                    let uncounted = &mut termmap::Uncounted::in_a_task(self.seen.stack());
                    let unify::Problem::Sort { level, .. } = &c.problem else {
                    let universe = if l.contains(' ') {
                    let unwritable = unwritable_at(st, c);
                    let unwritable = Vec::from_iter(writable.iter().map(Option::is_none));
                    let value = at.tidied.map_or(value, |tidied| tidied(st, value));
                    let value = read_back_to_show_in_steps(at.cx, st, None, whole, &[], left)?;
                    let what = if exact {
                    let what = job.asked.as_ref().map_or("type", |_| "term");
                    let whole = (spec.depth, zonked);
                    let written = matches!(v, unify::Variable::Written(_));
                    let written = place.asking(of, st, shown, |at, st| {
                    let written = written.over_the_variables(ts, &levels);
                    let written = written_at(el, c);
                    lets: (below, lets.moves()),
                    level,
                    level_names: self.metas.level_names(&self.level_names),
                    line.shown = false;
                    lines
                    lines: None,
                    lines[l as usize]
                    LinEv::Bind { .. } if node.elaborated.definition.is_some() => {
                    LinEv::Kernel { .. } => self.same_lets = 0,
                    live.shown(l) == fresh.shown(l)
                    lvl,
                    lvl,
                    lvl: self.k.lvl(),
                    many => format!(
                    mark,
                    match &self.metas.entry(root).origin {
                    mentioned.insert(l);
                    meta::Origin::Field { con, field, .. } => Some(Edit::Field {
                    meta::Origin::Implicit { head, binder, .. } => Some(Edit::Implicit {
                    meta::Origin::Placeholder { .. } => Some(Edit::Blank),
                    meta::Undetermined::Level(p),
                    meta::Undetermined::Meta(m),
                    module,
                    More::Binders => (
                    More::Patterns(block) => (
                    More::Telescope => (
                    name,
                    name,
                    name,
                    name: name.clone(),
                    name: self.metas.shown(m),
                    name: shown,
                    named = more.unwrap_or(named);
                    named.into_iter().filter_map(read_value).collect();
                    names
                    names.extend(lets);
                    names.not_in_scope_in(&text, &|l| cx.made_for(self, l), &|l| {
                    names.not_in_scope_in(&text, &|l| cx.made_for(self, l), &|l| {
                    names.retain(|name| text.contains(&**name));
                    names: spec.names.clone(),
                    names_a_held_form: held.one_named_in(self.terms(), (depth, *t)).is_some(),
                    new if new == all.len() => all.push(it),
                    None => crate::message::words(NOT_SHOWN),
                    None => Err("the term is too large to write out here. Make it a definition, and ask for that".to_string()),
                    None => format!("?ℓ{}", p.0),
                    None => format!("?ℓ{}", q.0),
                    None => format!("?ℓ{}", q.0),
                    None => Mentioned::AMetavariable {
                    None => noted,
                    None => return Rendered::not_shown(),
                    None => self.named_bare(row.name, whole),
                    None => self.seen.limit_felt(error::Limit::Steps),
                    None => Tm::Var(antt_terms::syntax::Ix(i)),
                    None => {
                    None => {
                    None => {
                    None if m.ends_with("(a hole)") => "the type mentions another hole".to_string(),
                    None if matches!(origin, meta::Origin::Hole { .. }) => Mentioned::AHole {
                    None if row.name.contains('.') && self.seen.is_written_nowhere_here(d) => {
                    None,
                    None,
                    note(terms.add(function), n, &mut fresh);
                    note,
                    note: crate::report::implicit_arguments(implicit),
                    now.note(ts, both, open, true);
                    now.note(ts, both.map(here), open, true);
                    of: self.origin_as_data(o),
                    of_a_later_refusal: None,
                    of_hovers: Vec::new(),
                    of_the_call.len() < of_the_value.len()
                    OfABoundary::BoundaryConditionFailedAfterWaiting {
                    one,
                    only_long: false,
                    open,
                    open: open[goal],
                    opened: self.amb.opened_in_a_guest.clone(),
                    other,
                    other_lines.push((entry.name.clone(), ty));
                    over,
                    over: full,
                    pair.stays_at_a_blank = matches!(one.written, WrittenAs::InAMark(..));
                    pairs.note(ts, [value, written], 0, false);
                    part_of_the_goal: None,
                    paths: Vec::new(),
                    paths_are_whole: false,
                    place: place.filter(|_| open),
                    place: spec.place.clone(),
                    placeholder: e.origin.site(),
                    places.push(hole);
                    plain,
                    plain,
                    printed_all();
                    projection: false,
                    quoted,
                    reach,
                    read(self, st, l, &mut lines[l as usize]);
                    read.or_else(|| definitions.get(l as usize).and_then(|e| e.definition))
                    read_back.borrow_mut().push(q);
                    record,
                    return as_it_is;
                    return crate::m!["replace the `_` at ", at, " with the term it stands for"];
                    return found;
                    return None;
                    return None;
                    return None;
                    return None;
                    return None;
                    return or_so_far(naming(st, (None, v), below, SHOWN_STEPS));
                    return true;
                    return;
                    return;
                    return;
                    return;
                    return;
                    root = of;
                    root.split(st, line)?.pop()
                    roots.push(side.term);
                    scope.name(lvl).to_string(),
                    seen_also_by,
                    self.as_the_text_writes_at_the_end(st, of, whole, InARecord::Type)
                    self.assign(l, b);
                    self.assign(l, b);
                    self.assign(lvl, crate::live_scope::LiveBinder { instance, ..b });
                    self.bound_once(st, kept, (plain, depth), true, &record.names.unwritable);
                    self.described(m),
                    self.hover_text(again.scope(), (e.depth, e.ty), (&e.at_sight, None));
                    self.in_operator_form(named.unwrap_or(head), *site),
                    self.level_legend(p).whose,
                    self.level_place(&lines, p).1,
                    self.metas
                    self.note_reads(st);
                    self.place_of(m),
                    self.restart = true;
                    self.restart = true;
                    self.seen = apart;
                    self.seen = seen;
                    self.side_jobs.push(job);
                    self.writes_the_projection(head, *site),
                    shown =
                    shown.extend(here);
                    shown.insert(l);
                    shown: shown_as_data.clone(),
                    shown_as,
                    shown_as: crate::matter::MetaName::shown_as(legend.name),
                    shown_as: shown_as(),
                    shown_as: shown_as(),
                    shown_as: shown_as(),
                    shown_as: shown_as(),
                    shown_as: shown_as(),
                    shown_as: shown_as(),
                    shown_in.blank_that_binds(self.terms(), l)
                    ShownTerm::of(&face_part),
                    ShownTerm::of(&got_part),
                    ShownTerm::of(&want_part),
                    side.at = at;
                    side.part_of_the_goal = Some(Box::new(error::Related::HeadOf(head)));
                    SidesThatWaited::Universe {
                    Some((_, action)) => format!(
                    Some((compared, [one, other])) => noted.beginning_with_where_they_differ(
                    Some((filled.ok()?.0, lvl))
                    Some((l, cx.display.written_by(id, name)?, value))
                    Some((read.put((ts, at.stack), depth, value), ty))
                    Some([Some(g), Some(w)]) => told_apart(names, [g, w], got, want),
                    Some([Some(g), Some(w)]) if got != NOT_SHOWN => {
                    Some(_) if let Some(line) = self.opens_with_its_line(cx, d) => {
                    Some(ast.span(*it)).filter(|at| ast.span(*f).end <= at.start)
                    Some(both) => cx.job_of_a_goal(st, self, both, shown.names, true, &shown.lets),
                    Some(format!(
                    Some(g) => format!(
                    Some(g) => Mentioned::ATermThatWaits {
                    Some(it) => return crate::elab::termmap::shifted(ts, it, 0, bound),
                    Some(Later {
                    Some(later.deeper),
                    Some(module) => {
                    Some(n) => n.to_string(),
                    Some(n) => n.to_string(),
                    Some(n) => n.to_string(),
                    Some(self.metas.zonk_to_show(ts, st, ty?))
                    Some(self.put_in_a_record(el, st, &written_now, false, (n, t), is))
                    Some(shared) => Some(shared),
                    Some(term)
                    Some(term) => quoted_part(names, term, full),
                    Some(types) => spec.types = types,
                    Some(whole) => self.named_as_said(whole),
                    sort,
                    sort.nindices == 0 && !sort.cons.is_empty()
                    span,
                    spec.types.retain(|&(t, _)| !lifts.named_in(ts, &[t]));
                    spent.update(|it| it + (st.steps() - began));
                    spent: st.steps(),
                    st,
                    stand_for,
                    stand_for,
                    stands_for: crate::matter::NotYet::of(
                    stands_for: self.described_as_data(*m),
                    std::mem::replace(text, Part::Words("".into())).with_every_implicit_written();
                    std::slice::from_ref(e),
                    std::slice::from_ref(e),
                    std::slice::from_ref(e),
                    std::slice::from_ref(e),
                    std::slice::from_ref(e),
                    stuck.retain(|d| !native(d));
                    stuck_on,
                    subject,
                    subject: who(*meta),
                    subject: who(*meta),
                    surface,
                    surface: None,
                    surface: self.display.written_by(id, name),
                    surface: self.display.written_by(id, written),
                    term,
                    term,
                    term: *g,
                    term: *t,
                    termmap::size_at_most(ts, t, SHOWN_STEPS as usize).map(|_| t)
                    terms.extend(told_as(st));
                    terms.get(ty),
                    Tm::Lam(_, t) | Tm::App(t, _) | Tm::The(_, t) => t,
                    Tm::Let(_, _, _, t) if termmap::keeps_an_annotation(terms, head) => t,
                    Tm::Pi(..) | Tm::Ext(..) | Tm::RecTy(_) | Tm::SubTy(..)
                    Tm::Pi(n, domain, cod) => {
                    to_name_it: crate::matter::NotYet::of(
                    to_read,
                    to_read: None,
                    todo.extend(
                    todo.push((definition, l));
                    todo.push(clauses);
                    told_beside: false,
                    true => Some(graph),
                    true => {
                    true,
                    true,
                    true,
                    true,
                    ts.add(match *lambda {
                    ty,
                    ty: annotated,
                    ty: l.ty,
                    ty: None,
                    ty: Some(Shown::text(ty)),
                    ty: t,
                    ty_lines: None,
                    ty_lines: None,
                    types.push(ty);
                    under_a_face,
                    under_other_binders: at_the_hole.any(|it| !c.has_the_binders_of(&it.1)),
                    unify::AboutKind::Ext { .. } | unify::AboutKind::Sub => {
                    unify::AboutKind::Ext { what } => {
                    unify::AboutKind::Overlap { earlier, .. } => show(st, *earlier, &mut shown),
                    unify::AboutKind::Overlap { former, .. } => {
                    unify::AboutKind::Sub => {
                    unify::AboutKind::TubeCap { former, .. } => {
                    unify::AboutKind::TubeCap { r, binder, .. } => {
                    unify::ConstraintState::Blocked { reason, .. } => reason.stuck(),
                    unify::ConstraintState::Failed => crate::report::Stuck::Deferred,
                    unify::Variable::Written(name) => Some(*name),
                    unnamed: false,
                    unwritable.push(l);
                    value,
                    value: l.value,
                    value: None,
                    value: Some(Shown::text(value)),
                    value_is_spare: false,
                    value_is_spare: false,
                    value_lines: None,
                    value_lines: None,
                    values_shown.push(FaceTerms {
                    variable(depth, l, 0),
                    variable: (name, level),
                    variable: scope.name(lvl as usize).to_string(),
                    variable: self.named_bare(variable, None),
                    Vec::from_iter(self.body_symbols.borrow().iter().copied()),
                    wants,
                    what,
                    what_it_projects(ts, st, same, &mut |_, t| t, |_, _| true, body)
                    which: self.first_open_as_data(open),
                    whole: false,
                    wide: Vec::new(),
                    wide_lines.push((entry.name.clone(), ty));
                    wide_values: Vec::new(),
                    with_its_sharing(&self.k, st, v).filter(|t| self.is_written_whole(st, el, *t));
                    writable &= !at.is_some_and(|&at| made.reach.is_out_of_reach(Lvl(at)));
                    written_there.resize(names.len() + lets.len(), true);
                    written_there.resize(names.len(), false);
                    WrittenAs::Call(call, ..) => read(st, call),
                    WrittenAs::Name(l) => Some(ts.add(Tm::Var(Ix(depth - 1 - l.0)))),
                    WrittenAs::Term(t, under)
                    WrittenAs::Whole(.., TypeTold::ByThePlace) => continue,
                    {
                    | WrittenAs::InAMark(t, under)
                    | WrittenAs::Whole(t, under, _) => {
                    |l: u32| (in_hand.iter()).any(|f| f.0.0 == l && is_a_variable_of(f, st, &c.cx));
                    |names: &[Name], name: &str| names.iter().any(|it| *ts.name_str(*it) == *name);
                    |t: &TmId| termmap::size_at_most(terms, *t, SHOWN_STEPS as usize).is_some();
                    || !(depth <= 300 || self.info.len().is_multiple_of(997))
                    || !reach.is_an_unnamed_hypothesis(Lvl(one.level)))
                    || !shown.unnamed_hyps.contains(&one.name)
                    || cut.is_some()
                    || i.cut.is_some()
                    || is_long(&i.ty, &text),
                    || reads
                    || s == cx.show_term_as_a_hover(st, self, t, cap),
                    || shared
                    || text == i.ty
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    })),
                    }),
                    }),
                    }),
                    });
                    });
                    });
                    });
                    });
                    });
                    });
                    });
                    });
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
                   (place, written): &(WrittenAt, WrittenHere),
                   st: &mut Reader<'_, '_>,
                   t: TmId| {
                !here
                !self.restart && self.applied.is_empty(),
                "" => "the term written here".to_string(),
                ": antt found no name for this file to unfold it by (no path leads from here to its module; antt can miss a module that passes it on, if this file does not import that module); use a lemma about it".to_string(),
                "`{}`{solved} is {} (introduced at ",
                "a lineage deeper than its context"
                "a resource limit was met while this goal was made ready to show, so a `?N` in it may be solved by now: {why}"
                "fill the hole in that term first".to_string()
                "give `{head}` its level arguments, `{head} {levels}`{} (all of them, in the order of its level parameters)",
                "if the body needs {it}, name {it} on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself; a line can name it in its own module and those below it, and everywhere if it is marked `unfoldable`)"
                "in a definition's signature, write `unfold … in` with {it} named around the part that has to compute, in brackets (if that leaves a blank open, as on the left of `≡`, around the whole equation); or mark `abbrev` what the type has to compute with; or define the type you need in a separate definition that has an `unfolding` line, and use its name (a signature, a `data` or a `record` declaration is read with nothing unfolded, whatever the `unfolding` line under it says; a definition unfolds by itself only if it is marked `abbrev` and unfolds nothing itself)"
                "put `{con} …` where its data type is known (a signature, an argument of known type, a typed `let`)",
                "put `{con} …` where its data type is known (a signature, an argument of known type, a typed `let`)",
                "the goals were changed before entry {from}, and nobody said so"
                "the live display names drifted from a fresh replay: live {s:?}, fresh {:?}",
                "the names of the second printing drifted from the first's: {text:?}, first {:?}",
                "was not admitted, so nothing is derived for it".into(),
                "write a λ that gives `{con}` its missing arguments and dimensions",
                "{said} {}",
                && !(one.quoted.ends_with(antt_text::print::CUT_MARKER)
                && !(self.side_jobs.iter()).any(|job| job.side.as_ref().is_some_and(is_long))
                && !made.reach.is_out_of_reach(Lvl(name))
                && !matches!(told, Some(antt_text::copy::TypeHead::Whole(..)))
                && !met.contains(&d)
                && !next.instance
                && !self.guard_of(d).into_iter().all(holds)
                && !self.guard_of(d).iter().all(holds)
                && !self.levels.contains(&p)
                && !self.side_jobs.iter().any(asked)
                && (matches!(one.made_for, Some(MadeFor::AHypothesis(..)))
                && (self.seen.row_of_kernel(&[KernelRef::Sealed(d)])).is_some()
                && a_blank_brings_one(lifts, lvl as u32)
                && antt_text::copy::as_a_part(ts, (part, l as usize), unwritable).is_some()
                && Arc::ptr_eq(&it.where_names, &self.where_names)
                && b.record.is_none()
                && count(d)
                && el.record_read(unit).is_some_and(|it| it.fields.is_empty())
                && entry.name != "_"
                && has_the_type(st, whole)
                && job.spec.is_ok()
                && let lambda @ (Tm::Lam(_, inside)
                && let Some((Some(place), _)) = self.places_of_goals.get(&nth)
                && let Some(def) = self.def_read(d)
                && let Some(job) = self.to_show_computed(cx, st, refusal.span, one)
                && let Some(record) = cx.record_of_the_variable(st, el, lvl as u32)
                && let Some(rest) = moved_down(terms, rest, 1)
                && let Some(shown) = by.names.get(*level as usize)
                && let Some(side) = &mut job.side
                && let Some(slot @ None) = out.get_mut(lvl.0 as usize)
                && let Some(Some(value)) = values.get(&(n - 1 - x.0))
                && let Some(way) = ways.first()
                && let Some(whole) =
                && let Tm::Pi(x, domain, rest) = ts.get(ty)
                && let Tm::RecordTy(unit, _) = terms.get(domain)
                && lifts.named_in(terms, &[value])
                && matches!(c.problem, unify::Problem::Value { .. })
                && matches!(entry.kind, EntryKind::Term | EntryKind::Def)
                && matches!(writable.get(name as usize), Some(Some(_)))
                && metas.level_solution(p).is_none()
                && said.contains(&format!("`{}`", one.quoted))
                && self.display.matched.has(Lvl(lvl as u32))
                && self.seeks
                && self.seeks
                && self.seen.something_stands_by_its_signature()
                && sl.0 < n
                && why.is_empty()
                && written_let[sl.0 as usize].is_none()
                &copier,
                &mentioned,
                &mentioned,
                &mut kept,
                &near,
                &pens.copier,
                &self.place(),
                ')' if round > 0 => round -= 1,
                '}' if curly > 0 => curly -= 1,
                '⦄' if white > 0 => white -= 1,
                (
                (
                (
                (!binders.is_empty()).then(|| {
                ("_".to_string(), None, false)
                (&c.problem, told.last_mut(), a_definition)
                (&el.unfolds, context.last_mut(), line.value)
                (&items.data(DataId(id(d.0)))?.sorts[sort as usize].name, all)
                (&wide, wide_values),
                ((_, false), Some(read)) => read.put((at.ts, at.stack), over, t),
                ((as_built, _), _) => as_built,
                (0..self.lvl().0 as usize).all(alike)
                ([part], [Some(_), Some(_)]) => (op, *part, Some(name)),
                (all.into_iter()).for_each(|(l, b)| self.step(|| LiveStep::Assign(l, b)));
                (anew.wide, anew.wide_values) = (record.types_of(&wide), wide_values);
                (as_a_term_states_it(), Remedy::NoNameToUnfoldItBy)
                (at.written).the_newest(MOST_PAIRS_READ, MOST_PAIRS_LOOKED_AT, &mut |w| {
                (b.hidden, b.gives_way) = (old.hidden, old.gives_way);
                (binders.get(left_out), terms.get(ty))
                (CK::Universe, m, _, _) => {
                (el.look_ups.all_were_read).set(!pens.copier.left_one_unread());
                (first.get(&symbol)).and_then(|(named, at)| Some((self.def_read(**named)?, **at)))
                (kept.iter_mut().zip(written_out)).for_each(|(t, now)| **t = now);
                (kind, lhs, rhs, parts) => {
                (lets.borrow_mut()).named_in((terms, &el.metas), st, (t, n), &|l| l < below)
                (LinEv::Bind { lvl, .. }, Some(definition)) => self.lets.push((lvl.0, definition)),
                (LinEv::Kernel { .. }, _) => self.same_lets = 0,
                (may && !seen.is_written_nowhere_here(d)).then(|| (d, whole.to_string()))
                (members.iter())
                (n == self.metas.entry(m).arity)
                (name, Some(note), false)
                (names.iter()).map(move |(_, item)| format!("{module}.{}", item.spelled()))
                (obligation((&[], &[], &[], &[]), &beside, (0, 0), t).0, None)
                (place, there, readings.left.get().checked_sub(1))
                (record, nth),
                (scope.found_again, scope.faces_bear) = (found, faces_bear);
                (self.goals.get(job.goal)).map_or(Vec::new(), |g| record.wide_values(g));
                (self.metas).unsolved_levels_in(self.terms(), shown.term(), &mut open.levels);
                (self.scope.found_again, self.scope.faces_bear) = (found.into(), faces_bear);
                (self.seen, &self.metas),
                (self.seen.data_read(sort.data)).map(|d| d.elim_prefix(sort.sort))
                (self.seen.names_a_part_at(&self.place(), head))
                (self.seen.terms(), &self.metas),
                (shown, (!both.is_empty()).then(|| both.join("; ")))
                (shown.levels.iter().map(|p| self.level_shown(lines(), *p))).unzip();
                (shown.not_in_scope).extend(pair_metas.not_in_scope.clone());
                (Some(quoted), None, unify::Problem::Value { lhs, rhs, .. })
                (spec.opened, spec.wholes) =
                (st.record_tele(ty)).is_some_and(|fields| fields.remaining(st) == 0)
                (terms.name(&k.to_string()), terms.add(x))
                (text, found)
                (text, found, Some(t))
                (text, note)
                (text, ShownMetas::default())
                (text, unnamed)
                (ty, body) = (rest, inside);
                (ty, left_out) = (rest, left_out + 1);
                (under == 0 && passes(call)).then_some(())?;
                (unwritable.is_none()
                (v.level as usize) < depth
                (whose(&pair_metas, &mut places), found)
                (whose(&pair_metas, &mut places), found)
                (writable.iter().flatten()).any(|written| &*terms.name_str(*written) == name)
                )
                )
                )
                )
                )
                )
                )
                )
                )))
                ));
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                );
                );
                );
                );
                );
                );
                *depth = n;
                *kept == self.goals,
                *last = Some((root, names_at_the_place(root)));
                *slot = Some(l.elaborated);
                *t = self.zonk_at_the_end(st, None, *t)?.0;
                *text =
                *told = type_at_sight_of(&self.k, st, l).or(*told);
                ..
                ..
                ..cx.clone()
                ..Default::default()
                ..Default::default()
                ..Default::default()
                ..self.job_to_show_computed(cx, st, at, one, false)
                .any(|(at, _)| ends_name(&printed[at + name.len()..], by_number))
                .any(|ast| ast.names_the_variable(self.binder_id(tok)))
                .any(|part| matches!(part, Part::Term(it) if std::sync::Arc::ptr_eq(it, print)))
                .any(|row| *row.of == **name && places.contains(&row.place))
                .chain(
                .chain(
                .chain(&self.arenas)
                .chain(faces.iter().flat_map(|(c, g)| [*c, *g]))
                .chain(faces.iter().map(|(c, _)| (*c, n)))
                .chain(fields.iter().map(|(.., ty)| *ty))
                .chain(opened.iter().flat_map(|(_, head, ty)| [*head, *ty]))
                .chain(room.limit.map(|bytes| (bytes, CutBy::Caller)))
                .collect()
                .collect()
                .collect()
                .collect(),
                .collect(),
                .collect(),
                .collect(),
                .collect(),
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect::<Vec<_>>(),
                .collect::<Vec<_>>();
                .copied()
                .copied()
                .copied()
                .count();
                .expect("two bounds at the least"),
                .filter(|&(t, _)| self.metas.undetermined_in(ts, t, true).is_none())
                .filter(|((at, _), _)| !a_proof(at))
                .filter(|(_, e)| crate::report::hypothesis_is_wide(e))
                .filter(|(_, line)| line.value.is_none())
                .filter(|(l, _)| !self.display.matched.has(Lvl(*l)))
                .filter(|(l, line)| {
                .filter(|line| !line.is_empty())
                .filter(|m| !named.contains(&metas.name_of(&self.metas.numbers(), *m).as_str()))
                .filter(|p| !named.contains(&self.metas.level_meta_legend(*p).name.as_str()))
                .filter(|side| side.of_a_later_refusal.is_none())
                .filter_map(|(l, line)| Some((l, line.ty?)))
                .filter_map(|(t, lvl)| {
                .filter_map(|one| one.shares(st, at.cx).map(|shared| (one, shared)))
                .filter_map(|position| match position {
                .filter_map(|v| match v {
                .find(|(x, _)| x == m)
                .find(|part| part.0 == level)
                .find(|part| part.0 == level)
                .find_map(|t| self.metas.undetermined_in(ts, t, true));
                .flat_map(|(t, _)| symbols_of(terms, *t))
                .flat_map(|g| g.context.iter().enumerate())
                .flatten(),
                .fold(head, |f, u| ts.add(Tm::App(f, part(u)))),
                .for_each(|(t, d)| note(t, d, &mut fresh));
                .for_each(|g| g.normal_note = Some(why.clone()));
                .into_iter()
                .into_iter()
                .is_some_and(|b| the_metavariable_that_is_a_type(st, b.ty).is_some()),
                .iter()
                .iter()
                .iter()
                .lets_to_show(st, &self.writable(el), false)
                .map(|&level| (level, &lines[level as usize]))
                .map(|((at, name), v)| {
                .map(|(at, _)| at)
                .map(|(bytes, by)| (bytes.saturating_sub(1).max(PRINT_CAP), by))
                .map(|(id, slot)| {
                .map(|(level, l)| LineTerms {
                .map(|(one, _)| one.head(at.ts, st))
                .map(|(value, steps)| line_not_shown(value, steps, begins.as_deref()));
                .map(|_| printed.next().expect("one per assumed"))
                .map(|_| Shown::text(printed.next().expect("a value per valued line")));
                .map(|def| self.named_bare(def.name, Some(&**def.name)))
                .map(|it| self.named_as_stated(cx, it))
                .map(|k| (!hidden(k)).then(|| of(k)))
                .map(|k| types_at_sight(k, st, &[ty], e.depth));
                .map(|l| !self.display.left_behind.has(Lvl(l)))
                .map(|l| scope.writable(l))
                .map(|name| ts.name_str(*name))
                .map(|site| crate::report::Waiting::at(self.src, *site))
                .map(|t| named_in(st, t, below))
                .map_err(|_| so_far)
                .map_or(&[][..], |spec| &spec.types);
                .map_or_else(|| numbers.shown(m.0), |(_, n)| n.to_string())
                .metas
                .min_by_key(|(bytes, _)| *bytes)
                .numbering_after(seen.holes_of_the_group())
                .ok_or(so_far)?;
                .or(dimensions.contains(&l).then_some(true))?;
                .or_else(|| *in_its_term.get(k - of_the_asker)?)
                .or_else(|| stated_by.map(|d| el.seen.where_a_definition_is_declared(d)));
                .show_with(&|p| match levels.get(p.0 as usize) {
                .show_with(&|q| match names.get(q.0 as usize) {
                .show_with(&|q| match names.get(q.0 as usize) {
                .standing_in(ast.tree()),
                .take_while(|tok| tok.span.end <= sp.end)
                .then(|| crate::report::native_laws(operations.iter().map(String::as_str))),
                .then(|| terms.add(Tm::Rec(terms.fields(&of_records)))),
                .then_some(text.glued)
                .unwrap_or_else(|| unwritable.iter().map(|it| !it).collect());
                .value
                .with_native_ops(seen.natives())
                .with_output_cap(crate::report::PRINT_CAP)
                .with_written_levels(levels.clone())
                .zip(&lines)
                .zonk_level(&antt_terms::level::Level::param(p, 0))
                .zonk_level(&antt_terms::level::Level::param(p, 0))
                .zonk_level(l)
                // (`?` and a number: only a further digit continues it)
                // (`◌>>◌` has its statement's place, and is not written)
                // (a boundary obligation whose maker gave no description)
                // (a call that the rewriting contracts can grow without bound: the visits are counted too)
                // (a case of an `elim` cannot name what the `elim` matches)
                // (a face or an interval point reads back with no metavariable in it: only the two
                // (a formula or a point of the interval: its text, and itself as a part of the message)
                // (a function in hand has a line only where something mentions it and it cannot be written: below)
                // (a goal that is printed again there needs the constants' names alone, which the session keeps)
                // (a native operation, which no line can name, only if there is nothing else)
                // (a refusal of the kernel's may be about the very thing that a print leaves out, such as a level)
                // (a sample that only a build with debug assertions keeps: it is printed again as it is and held to
                // (a stuck eliminator is shown as the call that it came from, unless the two sides then read alike)
                // (a telescope holds no `let`, so the `let`s that `body` names stand after it)
                // (an argument that is open in several parts is named once)
                // (an opened field may have another name here than in its record)
                // (as `Cx::show_term` prints it, and with the names that the print gave the context's variables)
                // (as a goal's line says "(not in scope)")
                // (as a term that is printed here names it: two modules may each declare that name, and a variable may hide it)
                // (as the words have it: a remainder of prunings is described as the metavariable that it came from, whose scope is narrower than "in scope there")
                // (at the blocks' own levels and variables, if it was declared under some of the blocks)
                // (by what the print shows: what is left out of a metavariable's arguments needs no explaining)
                // (each piece shown in the order its sentence has it, so that the message's ending
                // (else what the hint advises, as for sides that get a job; or what it would, had the text mentioned all that is shown)
                // (if the line shows that very call)
                // (it gets its name as one that has none of its own does, after the context's variables: so those are shown as a goal at the place shows them)
                // (it may have replaced any entry)
                // (Its variables get no types: the sides stand over the comparison's own context, whose entries need not be `cx`'s, and a
                // (made at the first variable that is met: it goes over the whole context)
                // (made first: the clause names the subject before those its prunings served)
                // (Neither could be written out at first, so that they read alike; and read back once more both could, since the first reading had forced what took the steps. Then the two
                // (not place_of: the words give m's own description, and the place must match them)
                // (of a line that was refused there is nothing to show)
                // (Of what the lost grant wrote out: it is paid for, and nothing is read or forced anew. Not for a line that was down to the last grant: a goal has at
                // (read back once more only where neither was written out)
                // (solved implicits filled in; an unfinished case's constant in it shown as the case's
                // (the kind under which the comparison was made, which need not be the finding's own: [`ElabError::reclassed`])
                // (the name an earlier surface slot wrote the level by still shadows the binders
                // (The projection is put together here: printed, it would be the name itself.)
                // (the reason quotes the kernel's sentence for the limit, except the step limit, the usual one here)
                // (the same as data; no induction hypothesis is told of where a comparison waited)
                // (the sides under the face's theory, as the maker compared them — a binder INSIDE
                // (the two as parts; they read alike, and do not now: the fuller prints were taken)
                // (the two sides are terms, and are read back at their type)
                // (the value likewise, at the depth that it is scoped at)
                // (Through a row for its module it is named in that module's own table, so it unfolds as it was declared to. It is stated as a term states it.)
                // (Through a row for its module it is named in that module's own table, so it unfolds as it was declared to. It is stated as a term states it.)
                // (what a blank keeps from being left out is left out beside its variable)
                // (what a nested action of a `do` statement gave)
                // (what is read back to be shown, for [`Self::holed_among_these`])
                // (what the text SHOWS is the metavariable of a term that waits, not what that waits for)
                // (whether that module passes it on as `unfoldable` is not known here)
                // (whether that module passes it on as `unfoldable` is not known here)
                // (With what the text at the blank writes put for what it cannot write: matches §20.7a. No telescope holds a function in hand, so those stand after it. One
                // (with what the text writes put for what it cannot write; the value stands at the `let`'s own depth)
                // a boundary obligation, in its maker's words: the face and the two sides as the
                // a definition the body cannot name is nobody's to use: leave it out (below puts
                // a side may print primed against a binder conversion went under; a cofibration or
                // an interval under no assumption over the same interval variables, as the
                // are shown, and the terms are those of the second reading. Where their prints are alike too, `told_apart` has left the words that stand for them.)
                // at each of its places. The text writes it at each, and the goal's small tasks evaluate it at each; and that the plain text is not whole has been
                // binders below it that no step accounts for (a context begun over a module's
                // have met, or a graph could not be shown at all.)
                // is recorded against the empty context and keeps the generic wording below
                // it back if something shown mentions it)
                // lists the metavariables in the order the reader meets them)
                // maker had them, read back in the constraint's context (conversion's, at the
                // maker's own message shows them — under the face's theory `k` would read `0`)
                // most nine others, and hundreds of beginnings would be more than anybody reads; 400 holes under 300 such lines took four times as long to check.)
                // otherwise cost a check of its own (`f {A} {B} (λ x. …)`: first `{A}`, then `{B}`)
                // outside it, as every surface slot does: keep it as a claim)
                // parameters): named first, from the facts alone
                // point it waited: the maker's extended by whatever binders conversion went under)
                // seen above. So a term that is larger than [`SHOWN_STEPS`] nodes as a tree is not shown. (The record's other walks remember the nodes that they
                // sides are searched for decided `_`, and only when the solver gave no reason)
                // term, by substitution at the depth the `let` stands at: earlier `let`s stay names)
                // that a name of the place hides is shown by another name, and told of as out of scope.)
                // the edit: at the one implicit whose scope excluded the variable when that is known (a single pruning), else at the root the reader wrote
                // the first printing, which stays in `info`. If either printing is cut or long the two are not compared:
                // the implicits inserted beside it that are unsolved too: said now, where each would
                // The reader bounds the term as a graph, not as a tree: a function type or a record type at a type's place gets no `let`, and stands as one node
                // they may have had different bounds.)
                // what stands between the two sides in the tube and face sentences
                // wrong type is worse than none.)
                // — only for a VALUE problem: a level or universe equation met under the boundary
                0
                0,
                0,
                [
                ],
                ];
                _ => (self.amb.opaque_fns.iter())
                _ => 2,
                _ => bare,
                _ => break,
                _ => EntryKind::Term,
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                _ => return (None, Vec::new()),
                _ => return None,
                _ => return None,
                _ => return None,
                _ => return None,
                _ => return Some(head),
                _ => self.said(definition.name).to_string(),
                _ => Shown::Introduced {
                _ => ty,
                _ => Vec::new(),
                _ => {
                _ => {}
                _ => {}
                _ if lost < MOST_TOO_LARGE_IN_ALL + MOST_AT_A_SIXTEENTH => 1,
                _ if lost < MOST_TOO_LARGE_IN_ALL => 0,
                a_definition |= matches!(node, Tm::Def(..));
                a_hover_names(&names.scope, &cx.display, below),
                a_part: None,
                about,
                about,
                after_fields,
                against,
                against,
                age: 0,
                all <= at.cx.lvl().0 && noted_in.has_the_binder_of(st, at.cx, all)
                all.push(l);
                anew.to_read = Some(self.to_read((&record, types), anew));
                anew.unnamed = line.anonymous && !mentioned[line.level as usize];
                anew[at] = Some(LineAnew {
                anon: writable[lvl as usize].is_none() && &*terms.name_str(b.name) == "_",
                any |= matches!(form, Tm::App(..) | Tm::Con(..))
                applied,
                applied.in_words(
                applied_only: false,
                as_it_is_shown(e, t);
                AsElaborated {
                asked.read(at, st);
                asked: None,
                asks |= !names.writable(l as usize)
                assumed.push(d);
                at = (*projected.entry((at.0, label)).or_insert_with(part), ty);
                at.in_words(con, as_written.as_deref(), field, in_operator_form, false)
                at: checked,
                at: o.site(),
                at: o.site(),
                at: r.span,
                at: self.place_of_text(lines(), o.site()),
                b.part_of = definition.and_then(part).map(Into::into);
                b.shadows = old.shadows;
                b.shadows.retain(|(s, _)| *s != newest);
                b.ty = el.as_declared(&this.k, st, x, b.ty).unwrap_or(b.ty);
                base = Some(i);
                begins: None,
                beneath.clear();
                beneath: beneath_as_data(&beneath),
                beside.retain(|it| told.insert(it.clone()));
                binder,
                binder: self.named_implicit(binder),
                binders = shown.names().to_vec();
                binders.push((name, domain, told));
                binders.push((x, domain));
                blank: self.place_of_text(&lines, e.origin.site()),
                body = rest;
                body = whole;
                both = read;
                bound,
                bound.extend(anew.map(|term| super::Bound {
                bound: Vec::new(),
                boundary.push(f);
                boundary: Vec::new(),
                Box<dyn Fn(Box<crate::matter::clauses::Waited>) -> crate::matter::Matter + 'f>;
                break;
                break;
                break;
                break;
                break;
                break;
                break;
                by_shape: None,
                by_value(st, &mut lines, &mut [&mut value], &mut d);
                c,
                call.is_some_and(|call| {
                calls: self.written.calls.clone(),
                closing
                cofibration: None,
                computed: None,
                computed: None,
                con = crate::names::shown(&con)
                con = crate::names::shown(&con)
                con = crate::names::written(con)
                con,
                con, short: true, ..
                constructor: head_named(con),
                context.push(Entry {
                context: c.cx.clone(),
                context: Vec::new(),
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                counted: false,
                crate::elab::termmap::shifted(ts, value, 0, depth - l),
                crate::matter::kernel_rejected::Finding::RefusedByTheKernel { refused, whose }
                crate::matter::Outstanding::WhatAMetavariableStandsFor,
                crate::matter::Outstanding::WhatDecidesAMetavariable,
                crate::matter::reason::Clause::WhyDifferent { why: Box::new(why) },
                crate::matter::ShownLevel::as_printed(printed)
                crate::message::antt_syntax::term(term.plain())
                crate::names::braces(Vec::from_iter(levels).join(", "))
                crate::report::ConstraintRef {
                crate::report::like_a_constructor_note_in_a_tuple(name, ty.as_str())
                cut.is_some()
                cut: None,
                cut: None,
                cx.blank_that_binds(self.terms(), l)
                cx.show_term_as_a_hover(st, self, t, cap)
                cx.written_lets_named_by(self.terms(), *t, depth, &[]),
                debug_assert!(
                decided_by: decided_by(b, true),
                decided_by: decided_by(m, false),
                decides: Vec::new(),
                defined: self.written.defined.clone(),
                definition: def.name.to_string(),
                definition: definition.to_string(),
                definitions,
                definitions,
                definitions: names.into_iter().map(|(_, item)| item).collect(),
                depth as usize,
                depth as usize,
                derived::dimensions_among_the_binders(self.terms(), *t, names)
                derived::free_levels(terms, t, d, &mut |l| spare[l as usize] = false);
                derived::free_levels(terms, written, l, &mut |below| {
                derived::free_levels(ts, body, binders.len() as u32, &mut |l| {
                derived::free_levels(ts, call, over, &mut |l| names |= levels.contains(&&l));
                derived::free_levels_once_shown(ts, &mut walked, t, d, &left_out, &mut |l| {
                derived::free_levels_once_shown(ts, seen, value, depth, &left_out, &mut |l| {
                derived::free_levels_shown(el.terms(), t, depth, &left_out, &mut |l| {
                describe: self.described(*m),
                describe: self.describes(o),
                dimensions.insert(l);
                el.lines_too_large.set(el.lines_too_large.get() + 1);
                el.metas.zonk_to_show(terms, st, o.value.0),
                elaborated,
                elaborated,
                else {
                enclosing: None,
                end = ts.get(f);
                end = ts.get(t);
                end: at.end,
                ends.any(|end| !text[end..].starts_with(|c: char| c.is_ascii_digit()))
                entries,
                Entry {
                entry.keep_a_value_with_a_form();
                EntryKind::Dim | EntryKind::Cof | EntryKind::Prf => None,
                EntryKind::Prf => as_written(&ty),
                env: None,
                Err("a dimension or a cofibration has nothing to compute".to_string())
                Err(cut) => the_beginning_of(el, cut),
                Err(limit) => {
                face: as_written(&c),
                faces: Vec::new(),
                faces_against: None,
                failure.related.extend(named.into_iter().map(asked));
                false => "write the type".to_string(),
                false => (spec, None),
                false => [one, other],
                false => copier,
                false => its_own(),
                false => no = between,
                false => Ok((goal, false)),
                false => opened_left_out += 1,
                false => or_so_far(naming(st, (None, b.ty), lvl, steps)),
                false => said,
                false => self.terms().each_child(node, &mut |part| todo.push(part)),
                false => term.into(),
                false => ty,
                false => vec![name.clone()],
                false => view_unless_defined(st, ty),
                false => {
                false,
                false,
                family,
                family,
                field,
                field: self.label_named(field),
                field: self.named_implicit(field),
                fields.push((field, ty, k));
                fields: Vec::new(),
                filled_in: false,
                FirstOpen::Level {
                for &(lvl, gives_way) in levels {
                for (_, m) in self.decided_as_told.iter().filter(|it| it.0 == c.site) {
                for (both, open) in above.these.as_calls(ts, depth) {
                for (l, written) in reach.writable_in(terms, *depth).into_iter().enumerate() {
                for (label, ty, k) in own.into_iter().rev() {
                for at in places {
                for f in el.amb.opaque_fns.iter().filter(|f| f.1.0 < n) {
                for l in levels {
                for l in outer.into_iter().flatten().filter(|l| *l < lvl.0 as usize) {
                for name in before {
                for side in sides.filter(|side| side.part_of_the_goal.is_none()) {
                for t in kept.iter() {
                format!(
                format!(
                format!(": {}", crate::report::native_operations([name.as_str()]))
                format!("give {it} {how}{brackets}{also}")
                format!("give {it} {}", self.how_to_give(root))
                format!("{mark}{}", name(self.seen.row(*g), passes))
                format!("{mark}{}", name(self.seen.row(one[0]), &Default::default()))
                forms,
                found = self.a_form(cx.k.theory(), d);
                found,
                found.names = Some(by.clone());
                found.names = Some(Rc::new(names));
                found.not_in_scope =
                found.not_in_scope =
                function: self.named_bare(name, None),
                gives_way: false,
                goal = filled.ok().flatten();
                goal,
                goal,
                goal: None,
                goal: None,
                graphs_steps.set(granted.saturating_sub(charged));
                has,
                has_its_lines.then_some(FaceTerms { at: face.at, value })
                head = (o.item.and_then(|item| self.item_to_write(item)))
                head = it;
                head = match terms.get(head) {
                head,
                head, binder, site, ..
                head: head_named(head),
                heads,
                held.push(antt_text::copy::Held {
                hidden: false,
                hint,
                hint,
                hypotheses,
                hypotheses: self.written.hypotheses.clone(),
                i.ty
                id: String::new(),
                if !a_graph {
                if !could_unfold.contains(&d) {
                if !heads.iter().any(|(from, _)| **from == o.head) {
                if !holed.iter().any(|(other, _)| *other == name) {
                if !is_a_function_in_hand(l)
                if !kept.is_empty()
                if !kept.iter().all(|t| small(**t)) {
                if !lets.as_ref().is_some_and(|lets| lets.has(l)) || values.contains_key(&l) {
                if !lifts.named_in(terms, &[written]) && lifts.named_in(terms, &[filled]) {
                if !places.contains(&hole) {
                if !stuck.iter().all(native) {
                if (o.value.1 as usize..n as usize).any(hidden) {
                if *shown == *w {
                if again {
                if anew[at].is_some() {
                if applied.item.is_none() && !applied.projection =>
                if capped {
                if crate::report::hypothesis_is_wide(entry) {
                if defined_so && writable[lvl as usize].is_none() {
                if el.def_read(d)?.level_params != levels {
                if f.term.is_some() {
                if found.len() == most || seen == looked_at {
                if granted == 0 {
                if here {
                if instance != self.scope.instance(lvl) {
                if job.asked.is_some() && lifts.named_in(ts, &roots) {
                if kept.len() == KEPT {
                if l < self.scope.depth() {
                if l >= self.scope.depth() || &*terms.name_str(*name) == "_" {
                if l as usize >= depth {
                if let (None, unify::Problem::Value { .. }) = (&c.about, &c.problem) {
                if let (Some(shown), Some(side)) = (print.upgrade(), &mut job.side)
                if let (Some(written), Some(value)) = (written, read(st, one.value)) {
                if let (true, unify::Problem::Value { lhs, rhs, .. }) = (no_reason, &c.problem) {
                if let crate::scope::ScopedKind::Function { clauses, .. } = &g.kind {
                if let Ok(spec) = &mut job.spec {
                if let Some((_, Some(con))) = self.metas.of_a_block.get(site) =>
                if let Some((names, typed)) = self.defined_at_a_blank(e, body, nearest_first)
                if let Some((of, Some((.., writable)))) = &*last
                if let Some((value, ty)) = typed(st)
                if let Some([Some(value), Some(call)]) = one.as_built.map(|both| both.map(built))
                if let Some(around) = self.around_a_hover((&cx, st), (there, &readings), ty) {
                if let Some(definition) =
                if let Some(made) = e.made_at.as_deref()
                if let Some(mut job) = self.to_show_computed(cx, st, refusal.span, one) {
                if lifts.named_in(ts, &roots) {
                if lvl.0 >= cx.k.lvl().0 {
                if made.len() == most || left <= 4 * SHOWN_STEPS {
                if no_reason {
                if no_reason {
                if old.written && old.hint != b.hint {
                if own.is_some_and(|own| own > from) && self.seen.out_of_reach(name).is_some() =>
                if rounds == BY_VALUE_ROUNDS {
                if says_something(w) {
                if self.scope.depth() > d {
                if self.scope.depth() > lvl.0 as usize {
                if st.steps() > until {
                if st.steps() >= spent_at {
                if stuck.iter().all(native) {
                if termmap::size_at_most(terms, read, 1 << 12).is_none()
                if values.is_empty() {
                if writable.get(l as usize).is_some_and(Option::is_none)
                if_mentioned: false,
                implicit: implicit.clone(),
                in_a_body: self.signature_state.is_some(),
                in_front = Some((
                in_private: Default::default(),
                in_scope: reachable,
                in_scope[l] && writable[l].is_none() && line.kind == EntryKind::Term
                info,
                instance: None,
                is_a_leafs: true,
                is_the_call: *by_its_call,
                it.edit = format!("({})", it.edit);
                job.reprint = Some(Reprint {
                job.spec = Err("filling in the solved metavariables of a `let` that it names met a resource limit".to_string());
                job.spec = Err(match self.metas.came_through.take() {
                job.spec = Err(String::new());
                jobs.push(job);
                kept.push((print.clone(), job));
                kept.remove(KEPT / 2);
                KernelRef::Def(d) | KernelRef::Sealed(d) if !passes.is_empty() => {
                kind,
                kind: *kind,
                kind: EntryKind::Term,
                kind: InfoKind::Checked,
                kind: line.kind,
                l.shown && !l.anon && l.ty.is_some_and(|t| !open(t))
                l.ty.into_iter().chain(value)
                labels: (labels.iter().map(|l| terms.name_str(*l).to_string())).collect(),
                lambdas.push(lambda);
                last = (*of, k);
                laws: crate::report::native_laws([name.as_str()]),
                left_blank: false,
                legend.name, legend.whose
                legend.whose.into(),
                let &(_, ty, k) = fields.iter().find(|(field, ..)| *field == label)?;
                let ((t, _, beside, written), binders, _) = as_it_is_shown(e, t);
                let ((text, noted, _), cut, _) =
                let (_, l) = named.iter().find(|(w, _)| *w == m)?;
                let (between, between_part) = match &about.kind {
                let (closing, more) = self.whose(&self.not_named(&named, shown)).into_reason();
                let (depth, of) = (record.names.names.len() as u32, (nth, &record.names));
                let (face, face_part) = show(st, about.face, &mut shown);
                let (face_shown, got_shown, want_shown) = (
                let (got, got_term) = show_at(st, Some(sides_ty), about.got, &mut shown);
                let (got_part, want_part) = (as_part(got_term), as_part(want_term));
                let (granted, before) = (graphs_steps.get(), st.steps());
                let (implicit, ty) = along(st, head, &o.labels)?;
                let (is, cap) = (InARecord::Type, crate::report::PRINT_CAP);
                let (KernelRef::Def(d) | KernelRef::Sealed(d)) = row.kernel else {
                let (kind, lhs, rhs, as_shown) = sides(self, st, c, None);
                let (levels, variables) = shared.unwrap_or((0, 0));
                let (live, fresh) = (names.scope(), fresh.scope());
                let (mut head, mut n) = (node, 0);
                let (mut over, mut beside, mut written_there) = (at.clone(), beside, written_there);
                let (mut telescopes, mut unwritable) = (vec![None; names.len()], unwritable);
                let (mut texts, names) = cx.show_terms_naming(st, self, &[t], &[], false);
                let (mut texts, names) = shown_in.show_terms_naming(st, self, &[t], &[], false);
                let (name, told) = match (*at, names.get(at)) {
                let (of, fields) =
                let (of, own) = self.fields_of(st, el, next, (true, false));
                let (Ok(ty), Ok(value)) = (ty.transpose(), value.transpose()) else {
                let (one, other, stand_for, named) = levels_now(&[lhs, rhs]);
                let (own, of_lets) = weighed(terms, t, n, nodes);
                let (pair, reason) = (pair_as_data, the_solvers.clone());
                let (pair, reason) = (pair_as_data, the_solvers.clone());
                let (places, others): (Vec<_>, Vec<_>) = (shown.into_iter())
                let (root, line) = (
                let (shown, note) = under_the_telescope(st, e, t);
                let (text, _) = texts.next().expect("a text for each term");
                let (text, _) = texts.pop().expect("a text for the term");
                let (text, _) = texts.pop().expect("a text for the term");
                let (text, named) = texts.next().expect("a text for each term");
                let (text, shown) = obligation(scope, &beside, (0, leading), body);
                let (text, unwritable) = under_the_telescope(st, e, closed);
                let (want, want_term) = show_at(st, Some(sides_ty), about.want, &mut shown);
                let (wants, has, stand_for, named) = levels_now(&[wants, has]);
                let (x, id, own) = link;
                let [a, b] = values.map(|v| cx.k.here(st, v));
                let [a_type, its_value] =
                let [got, want] = match again {
                let [got_term, want_term] = match again {
                let [l, r] = &later.quoted;
                let [lhs, rhs] = as_shown.filter(|[l, r]| l != r).unwrap_or([lhs, rhs]);
                let action = actions.iter().find(|(at, _)| at.0 as usize == lvl);
                let action = crate::scope::nested_action_of(&made.by)?;
                let again = match [got_term, want_term] {
                let against = value.and(filled.or(line.ty));
                let alike = |l| {
                let all = noted_in.lvl().0;
                let all = st.m.terms.labels(labels).iter().zip(types).zip(0..);
                let also = match beside.as_slice() {
                let among =
                let anew =
                let anew = job.reprint.get_or_insert_with(as_recorded);
                let argument = cx.display.argument_bound_at(*lvl);
                let as_noted = above.noted_in.assumes_as(at.cx);
                let as_part = |term: Option<TmId>| match term {
                let as_shown = as_shown.map(|both| both.map(text));
                let asked = |definition| error::Related::Abstract { definition };
                let at = entered.0;
                let at = meta::Applied {
                let bare = (variable || (root == *of && first == head))
                let barred_in = self.shut_in(d, row.name, row.unfoldable);
                let before = std::mem::take(&mut spec.opened);
                let body = Tm::ExtBody(part(family, n), ts.add(Tm::Sys(ts.args(&[]))));
                let both = [
                let both = [(ts.name("0"), t), (ts.name("1"), ty)];
                let both = cx.k.eval(st, ts.add(Tm::Rec(ts.fields(&both))));
                let both: Vec<&str> = note.as_deref().into_iter().chain(more).collect();
                let bound = |st: &mut Reader<'_, '_>| {
                let brackets = self.in_brackets_if_projected(*site);
                let branch = e.theory.clone();
                let built = |t: TmId| {
                let charged = (st.steps() - before).max(SHOWN_STEPS / 16);
                let clause = covered_by(e);
                let closing = whose(&shown, &mut places);
                let cut = so_far.take().filter(|_| steps != LINE_GRANTS[2]);
                let cx = Cx {
                let d = (*depth as usize).min(cx.k.lvl().0 as usize);
                let d = seen.definition_met(whole)?;
                let defined =
                let defined_so = line.value.is_some() || matches!(line.too_large, Some((true, _)));
                let definitions = definitions.get_or_insert_with(|| self.as_elaborated());
                let edit = match servers.as_slice() {
                let edit = |m: antt_terms::syntax::MetaId| match &self.metas.entry(m).origin {
                let entered = (at.span, at.about, kind == InfoKind::Name);
                let entry = st.m.at_index(st.m.scope_of(of), i - bound);
                let fields = Vec::from_iter(fields.iter().map(part));
                let filled = el.metas.zonk_to_show_what_the_kernel_shows(terms, written);
                let filled = filled.ok()?;
                let filled = self.filled_in(st, &mut kept.sizes, (face.value, depth), of);
                let filled = self.filled_in(st, &mut kept.sizes, (t, depth), of);
                let filled = ty.flatten();
                let first = antt_text::show::first_name(&head);
                let first = |clause| *first_of_its_clause.entry(clause).or_insert(site) == site;
                let fit = a_hover_names(again.scope(), &e.reach.display, e.lets.0);
                let fit = read_again::is_small(ts, t) && !self.metas.holds_any_metavariable(ts, t);
                let fits =
                let form = self.a_form(cx.k.theory(), d)?;
                let found = self.scope.found_again.clone();
                let found: Found<'_> = Box::new(move |waited| {
                let found: Found<'_> = Box::new(move |waited| {
                let free = i.0.checked_sub(under)?;
                let full = again.is_some() && got != want;
                let further = shown_in.k.lvl().0 - cx.k.lvl().0;
                let graph = graph.map(|t| named_in(st, t, below))?;
                let graph = read_back_a_graph_to_show(&this.k, st, v, &[], (None, None), granted);
                let head =
                let head = heads.iter().find(|(from, _)| **from == o.head)?.1?;
                let head = printed.next().expect("an opened name's head");
                let head = ts.add(Tm::Def(d, ts.level_args(&levels)));
                let helpers = helpers.get_or_init(|| el.helpers_in_view(depth, &no_entry));
                let here = *hole == g.span;
                let here = self.amb.opened_in_a_guest.clone();
                let hidden = newly.into_iter().map(|l| (l, None));
                let hidden = |l: usize| writable[l].is_some_and(|w| *terms.name_str(w) == *name);
                let how = self.how_to_give(root);
                let in_operator_form = self.in_operator_form(con, *site);
                let instance = (instances.iter().find(|it| it.0.0 as usize == lvl)).map(|it| it.1);
                let is = InARecord::ValueOf(lvl);
                let it = (entered, apart.clone(), *ty);
                let it = if part {
                let it = if part {
                let item = self.named_as_stated(cx, def.name);
                let kept = (cx.place_in_a_leaf(), written);
                let kept = self.metas.decided_placeholders();
                let l = *l as usize;
                let l = lvl.0 as usize;
                let l = lvl.0 as usize;
                let label = terms.name(label);
                let last = last_place.borrow();
                let left = st.steps_left();
                let left_out = |l: u32| !scope.writable(l as usize);
                let legend = self.level_legend(p);
                let lent = |label: &String| {
                let levels: Vec<_> = (0..levels).map(own).collect();
                let line = &record.lines[at];
                let lines = self.toks.lines(self.src);
                let lines = self.toks.lines(self.src);
                let m = *(on.iter().find(|b| !self.metas.is_hole(**b)))
                let m = self.metas.waits_on(m).first().copied().unwrap_or(m);
                let made = el.toks.nth_generated(id.unwritten_number()?)?;
                let may = row.unfoldable || at_home(whole, row.name, seen.prefix());
                let mentions = match through {
                let mentions = Mentioned::ALevel {
                let more = clause.is_some_and(first).then_some("this text is checked in each case that a name or `_` on the left covers, so one term must serve them all; or give a case a clause of its own");
                let mut all = Vec::new();
                let mut at_the_hole = (self.binders_at_holes.iter()).filter(|it| Some(it.0) == hole);
                let mut b = Self::facts(cx, st, el, lvl.0, *surface, Some(*name));
                let mut b = Self::facts(cx, st, el, lvl.0, Some(*name), None);
                let mut beside: Vec<String> = (0..self.metas.len() as u32)
                let mut ends = text.match_indices(&name).map(|it| it.0 + name.len());
                let mut fresh = LiveNames::of(self, st, el);
                let mut has_its_lines = true;
                let mut holed = self.holed_among_these(None, &shown_terms, stuck_on);
                let mut intersected = false;
                let mut kept = self.last_prints.borrow_mut();
                let mut line = std::mem::replace(&mut lines[lvl as usize], blank());
                let mut named = Vec::from_iter(named.map(|it| it.name.to_string()));
                let mut named: Vec<String> = Vec::new();
                let mut named: Vec<u32> = Vec::new();
                let mut noted = ElabError::of(c.site, found(waited));
                let mut noted = noted.with_related(places.clone());
                let mut own = self.unfolds.iter().flat_map(|lifts| &lifts.plans);
                let mut root = *meta;
                let mut root = *of;
                let mut roots = Vec::new();
                let mut roots = Vec::new();
                let mut servers = Vec::new();
                let mut shown = ShownMetas::default();
                let mut shown: Set<u32> = Set::default();
                let mut stuck = Vec::from_iter(stuck.into_iter().flatten());
                let mut told: crate::hash::Set<String> = crate::hash::Set::default();
                let mut written = WrittenHere::of_a_goal(cx.k.env());
                let name = el.text(*name);
                let name = format!("`{}`", item.spelled());
                let name = format!("`{}`", named.spelled());
                let name = scope.name(lvl).to_string();
                let named = (&lets, &*again.scope(), &*e.reach.display, e.lets.0);
                let named = (o.name.clone(), o.labels.clone(), implicit);
                let named = as_written.as_deref().filter(|_| applied.opened.is_some());
                let named = match whole.filter(|_| row.name.contains('.') && barred_in.is_none()) {
                let named = stuck.iter().filter_map(|d| self.def_read(*d));
                let named: Vec<&str> = named.iter().map(String::as_str).collect();
                let names = &record.names;
                let names = c.names(st, terms, &defined, &kept);
                let names: Scope<'_> = (&names, &records, &telescopes, &unwritable);
                let native = |d: &DefId| self.metas.natives().ops.contains(d);
                let newest = b.hint.clone();
                let note = crate::report::out_of_scope_at_a_blank(&others, &places);
                let note = match action {
                let noted = match &in_front {
                let of = (of, InARecord::Face(None));
                let of = (of, InARecord::Type);
                let old = self.scope.facts(l);
                let on = through.map_or(Vec::new(), |g| self.metas.waits_on(g));
                let open = one.noted_in.lvl().0 - shared;
                let open = one.noted_in.lvl().0 - shared;
                let open = |t| el.metas.holds_any_metavariable(terms, t);
                let opened = opened_in(&of_the_group, guest)?;
                let origin = &self.metas.entry(m).origin;
                let origin = self.metas.level_origin(p);
                let outer = argument.map(|name| self.scope.would_take(&terms.name_str(name)));
                let own = own
                let own = |j| ts.level(antt_text::copy::own_level(&el.level_bounds, j));
                let part = |t| antt_text::copy::as_a_part(terms, (t, lvl.0 as usize), |_| true);
                let part = || terms.add(Tm::Proj(at.0, label));
                let place = error::Related::Introduced {
                let place = place.clone();
                let place = self.level_place(&lines, p).1;
                let plain = filled.unwrap_or(face.value);
                let printed =
                let Reach { surface, display } = e.reach.clone();
                let read = (read.binary_search_by_key(&l, |it| it.1).ok()).map(|at| read[at].0);
                let read = self.read_back_the_arrows(k, st, &e.from, named)?;
                let read = |st: &mut Reader<'_, '_>, v: Val| {
                let read = |st: &mut Reader<'_, '_>| types_named_by((k, lets), st, ts, spec);
                let read_back = std::cell::RefCell::new(Vec::new());
                let read_value = |l: u32| {
                let reason = the_solvers.clone();
                let record = Some(record);
                let records = c.records(st, &self.metas, terms);
                let root = under.map_or(root, |it| it.1);
                let row = el.seen.row(g);
                let row = seen.row_of_kernel(&[KernelRef::Sealed(d), KernelRef::Def(d)])?;
                let scope = (
                let sections_places: Vec<Name> = (e.made_at.as_deref().into_iter())
                let seen = &mut Default::default();
                let seen_also_by = servers.iter().map(|k| who(*k)).collect();
                let shared =
                let shared = row.module.shared_with(&el.place().blocks);
                let shared = with_its_sharing(&self.k, st, v);
                let show = |st: &mut Reader<'_, '_>, v: Val, shown: &mut ShownMetas| {
                let show_at = |st: &mut Reader<'_, '_>,
                let shown = l < n && !self.display.hidden.has(Lvl(l));
                let shown = scope.name(lvl);
                let shown = self.showing_what_is_not_found_again(cx, st, |el, st| {
                let shown: Vec<TmId> = (e.parts().iter())
                let sides = jobs.iter_mut().filter_map(|job| job.side.as_mut());
                let sides_ty = Some(about.ty);
                let site = e.origin.site();
                let sizes = &mut kept.sizes;
                let Some(next) = to_come.pop() else { break };
                let Some(written) = written_let[l as usize].or(elaborated[l as usize].definition)
                let Some(written_out) = written_out else {
                let stuck = [*lhs, *rhs].map(|v| self.stuck_at(c.cx.theory(), st, v));
                let stuck = match &c.state {
                let stuck_on = self.assumed_where_they_differ(c.cx.lvl(), st, *ty, [*lhs, *rhs]);
                let subject = who(*meta);
                let t = crate::elab::termmap::shifted(self.terms(), *t, 0, further);
                let t = el.metas.zonk_to_show(el.terms(), st, t);
                let t = el.with_patterns_folded(&self.k, st, t);
                let t = metas.zonk_to_show(ts, st, e.ty_tm());
                let t = metas.zonk_to_show(ts, st, e.ty_tm());
                let t = this.put_in_a_record(el, st, &written_now, true, (lvl, t), is);
                let t = unfold::HeldByLets::none(&branch).put(self, (0, t), is, cap);
                let telescopes = telescopes_in(&in_hand, st, &c.cx);
                let term = (lambdas.iter().rev()).fold(whole, |t, lambda| {
                let term = copied(scope, t).with_every_implicit_written();
                let term = self.bound_once(st, &mut kept, whole, true, &names.unwritable)?;
                let terms = self.seen.terms();
                let text = |part| crate::message::antt_syntax::part(&part).into_owned();
                let there = later.guest.and_then(|it| guests.get(&it));
                let there = there.and_then(|it| opened_in(&of_the_group, it.0));
                let through = self.metas.came_through.take();
                let Tm::Meta(m) = ts.get(head) else {
                let Tm::Pi(hint, _, codomain) = ts.get(rest) else {
                let Tm::Pi(hint, domain, rest) = ts.get(body) else {
                let ty = (filled.or(line.ty)).and_then(|plain| {
                let ty = (line.ty).map(|t| self.filled_in(st, sizes, (t, depth), a_type));
                let ty = (ty != Val::NONE).then(|| read_back_to_show(&cx.k, st, ty, &[]));
                let ty = metas.zonk_to_show(ts, st, e.ty_tm());
                let ty = printed.next().expect("an opened name's type");
                let ty = root.eval(st, ty);
                let ty = self.k.lookup(st, n - 1 - l).expect("in range").ty;
                let ty = st.head_in_a_share(b.ty);
                let ty = ty.flatten().unwrap_or_else(|| ts.add(Tm::Prf));
                let ty = ty.map(|v| cx.k.here(st, v));
                let ty = ty.or(filled);
                let type_of = |st: &mut Reader<'_, '_>, r| {
                let typed = |st: &mut Reader<'_, '_>| {
                let under = symbols(ts, &line).and_then(|line| {
                let unnamed = names.not_in_scope_in(&text, &|l| shown_in.made_for(self, l), &|l| {
                let unnamed = || crate::matter::clauses::UnnamedHypotheses(Vec::new());
                let until = st.steps() + st.steps_left().saturating_sub(1);
                let unwritable = unwritable_at(st, &c);
                let v = at.cx.eval(st, call);
                let v = st.in_a_share(|st| st.through_the_numbered(v))?;
                let value = (line.value).map(|value| self.filled_in(st, sizes, value, its_value));
                let value = (value.or(line.value))
                let value = anew.or(filled)?;
                let value = crate::names::chain(&head, bare, labels);
                let value = l.value.map(|(t, _)| t);
                let value = self.definition_at(st, l).and_then(|v| {
                let value = value.flatten().zip(line.value.map(|(_, d)| d));
                let values: Map<u32, (TmId, u32)> =
                let variable = matches!(terms.get(root), Tm::Var(_));
                let visits = 16 * BY_VALUE_NODES as u64;
                let waited = Box::new(crate::matter::clauses::Waited {
                let whole = (plain, names.names.len() as u32);
                let whole = self.def_read(d).map(|def| &**def.name);
                let written = crate::elab::termmap::shifted(ts, written, 0, depth - under.0);
                let written = match one.written {
                let written = written_at(self, &c);
                let written_out = termmap::visiting_at_most(el.seen.stack(), visits, |s| {
                let WrittenAs::Whole(written, under, TypeTold::ByThePlace) = one.written else {
                let x = Tm::Var(antt_terms::syntax::Ix(n - 1 - lvl));
                lets.follow(&first_lets, e.lets.1, st);
                level_names: self.metas.level_names(&self.level_names),
                level_places = named;
                level_places = named;
                levels = crate::names::braces("…")
                levels(0),
                line.begins = cut.map(|cut| the_beginning_of(el, cut));
                line.kind = EntryKind::Def;
                line.kind = EntryKind::Def;
                line.too_large = Some((false, steps));
                line.value = Some((t, lvl));
                LINE_GRANTS[0]
                LINE_GRANTS[1]
                LINE_GRANTS[2]
                lines: None,
                lines: None,
                lines: Vec::new(),
                lines[lvl as usize] = line;
                lines[lvl].value = Some((value, d));
                LinEv::Bind {
                LinEv::Bind {
                LinEv::Bind {
                link = (next.0, of, own);
                live.printed(self.printed_early.len());
                loop {
                LParen => depth += 1,
                lvl,
                lvl: self.k.lvl(),
                m = from;
                made.insert(value, jobs.len());
                marks
                match &about.kind {
                match *places.entry(entered).or_insert(all.len()) {
                match barred_in {
                match node.ev {
                match opened.len() < MOST_OPENED && st.steps() < spent_at {
                match shared.filter(fits) {
                match shown.goal_tm {
                match st.broken_off_at(until, read) {
                match this.is_written_whole(st, el, graph) {
                match ts.get(body) {
                match value(st, entry, room) {
                matches!(bound_in, BoundIn::ATupleOfNames),
                matches!(one.made_for, Some(MadeFor::AHypothesis(..)))
                matches!(row.kernel, KernelRef::Con(c) if self.seen.con_shares_its_name(c));
                matches!(self.ast.get(e), Head(_) | Proj(..) | ProjN(..))
                matches!(v, unify::Variable::Unwritable(_))
                mentions: Box::new(mentions),
                met.push(d);
                met.push(d);
                met_before_a_stop: false,
                meta,
                meta,
                meta,
                meta::Origin::Hole { .. } => Shown::Hole { shown_as, at },
                meta::Origin::Placeholder { .. } => Shown::Blank { shown_as, at },
                MetaName::shown_as(shown.name_of(&self.metas.numbers(), *m)),
                module: NamedItem::made(Some(&module), None, self.module_said(&module), false),
                moved_down(ts, fit.then_some(t)?, over.checked_sub(line.level)?)
                n - o.value.1,
                n: self.metas.number(r.id),
                name,
                name,
                name,
                name,
                name,
                name,
                name.clone_from(shown);
                name: crate::names::shown(&shown_as.name).into_owned(),
                name: self.metas.shown(m),
                name: shown.name_of(&self.metas.numbers(), *m),
                named
                named.extend((l < shared).then_some(l))
                named.extend((opened.remove(&l)).map(|(value, over)| {
                named.push(self.named_as_stated(Some(cx), &definition));
                named.retain(|l| writable[*l as usize].is_none());
                named_if_mentioned: false,
                names.push((name, value));
                names.push(name);
                names: (**by).clone(),
                names: Default::default(),
                names: record.names.clone(),
                names: Vec::new(),
                names: Vec::new(),
                nodes.insert(*l, value.map_or(u64::MAX, |t| written_out(t, &nodes)));
                None
                None => !writable.iter().any(named),
                None => "_".to_string(),
                None => "fill that hole first".to_string(),
                None => "replace that `_` with the term it stands for".to_string(),
                None => (
                None => (as_a_term_states_it(), remedy),
                None => (self.said(&name).to_string(), remedy),
                None => cx.normal_form_job(st, self, *t, names.clone(), false, &[]),
                None => error::Legend::default(),
                None => matches!(
                None => piece,
                None => self.applied[keep].1,
                None => self.lin.clone(),
                None => self.named_bare(self.seen.short(&whole), Some(&whole)),
                None => self.note_a_type_not_shown(at, kind, self.run_in(cx, st)),
                None => self.said_of(row.kernel, whole).to_string(),
                None => ts.add(Tm::Var(antt_terms::syntax::Ix(i + depth - level.0 + bound))),
                None | Some(Form::ProofSort(_)) => LevelKind::Prf,
                normal_note: None,
                note,
                noted
                noted = Some(self.deciding(|| {
                noted.kind = c.kind.clone();
                noted: Default::default(),
                obligation((&[], &[], &[], &written), &beside, binders, t).0
                of,
                of: in_words(what),
                Ok(ty) => legible(self, st, ty),
                Ok(z) => z,
                Ok::<(), antt_terms::store::ResourceLimitExceeded>(())
                Ok::<_, ()>(ts.add(Tm::Var(antt_terms::syntax::Ix(i + n - l + under))))
                one |= lets.iter().any(|it| it.1 == l) && (deeper.is_some() || !held.one_is_by(l));
                open.kind.opens_bracket()
                opened.retain(|((other, ..), ..): &((String, _, _), _, _)| other != name);
                opened: Default::default(),
                opened: Vec::new(),
                opened_left_out: 0,
                other => other,
                other => unreachable!("a seal's face is a conjunction of symbols, not {other:?}"),
                out.push(' ');
                outer,
                Outstanding::WhatDecidesAMetavariable,
                over,
                over: full,
                own.saturating_add(of_lets)
                pair_decided(st, &mut pair_metas);
                pair_decided(st, &mut pair_metas);
                part = &self.metas.entry(*from).origin;
                Part::from(pens.copy(names, floor, beside, t)).of_a_term_that_failed_its_check()
                Part::Term(term) => std::sync::Arc::unwrap_or_clone(term)
                Part::Term(term) | Part::Clipped(term, _) => {
                part_of: None,
                parts.note(ts, both, 0, false);
                parts: &parts.borrow(),
                parts: Default::default(),
                parts: Default::default(),
                passed_on_by = passed_on_by.take().or(self.seen.passed_on_by(whole));
                paths: false,
                piece = self.metas.zonk_to_show(ts, st, piece);
                piece = shown_as_variables::Hovered::new(self.seen, &type_of).shown(st, piece, 0);
                place,
                place,
                place.asking(of, st, in_hand.iter(), |at, st| asked.put(at, st, depth, t))
                place: record.place.clone(),
                places,
                places.extend(more);
                postponed,
                printed_all();
                probe: None,
                projections: None,
                proper: false,
                question: None,
                quoted: text.print().into_text(),
                read(self, st, lvl, &mut line);
                read_as_a_graph.set(true);
                read_back(this, st, v, (below, true))
                read_back_to_show_in(at.cx, st, None, v, &[])
                read_before.extend(known.map(|it| (it, shown.clone())));
                readings.left.set(left);
                record: None,
                record: None,
                records,
                records,
                records.push((lvl, named.unwrap_or_default(), 0));
                records: Vec::new(),
                refusal(mentions).about(m).with_related(vec![place])
                refusal(mentions).about_a_level(p).with_related(vec![place])
                refusal.related.push(it);
                refused,
                refused,
                related.push(error::Related::Decided {
                reprint: None,
                reqs.push((d as usize, v));
                rest = codomain;
                return !next.is_some_and(|c| c.is_ascii_digit());
                return (0..n).fold(ts.add(body), |b, _| ts.add(Tm::Ext(ts.name("_"), b)));
                return (args.iter()).fold(part(f, 0), |f, &u| ts.add(Tm::App(f, part(u, 0))));
                return (t, false);
                return all;
                return answer;
                return as_it_is;
                return as_it_is;
                return crate::names::shown(row.name).into_owned();
                return found;
                return lost(steps);
                return None;
                return None;
                return Ok(ts.add(Tm::Var(Ix(i + bound))));
                return Said::ready(crate::names::shown(&format!("{text}.{own}")).into_owned());
                return Said::ready(format!("{behind}.{}", crate::names::shown(own)));
                return Said::ready(self.whole_name_said(&format!("{}.{own}", way.path())));
                return said;
                return said;
                return Some(text(st, (st.m.text_in(ty), 0), ty, room));
                return Some(ts.add(Tm::Con(st.con(c), ts.args(&fields))));
                return t;
                return true;
                return;
                return;
                return;
                return;
                root.check(st, term, ty).is_ok()
                rounds += 1;
                RParen => depth -= 1,
                RParen if depth == 0 => lacks_before += 1,
                run,
                run: Some(self.run_in(cx, st)),
                S::Failed => ("which does NOT have the type expected here.".to_string(), None),
                S::Left => ("which still waited when the elaboration of this declaration ended: antt could not yet tell whether it has the type expected here. Fix the declaration's other errors, or write out its `_` and omitted arguments, and check again.".to_string(), None),
                S::Left if refused_at.is_some_and(|at| r.span.covers(at)) => {
                S::LetThrough => (
                S::Waits { root, through } => {
                S::WaitsForLevels => (
                said: crate::report::waiting_note_text(self.metas.number(r.id), &what, &said),
                said: in_words(what),
                Said::Limit(limit) => said.push(antt_text::words::in_words(limit).to_string()),
                Said::Term(_) => said.push(shown.next().expect("a print for each term")),
                Said::Term(shown) => Some(shown),
                Said::Words(words) => said.push(words.clone()),
                scope.tell_the_record(lvl, TypeHead::Whole(ty, full));
                seen += 1;
                seen.for_a_refusal_alone(|apart| {
                self.amb.opened_in_a_guest = here;
                self.amb.opened_in_a_guest = there.or(here.clone());
                self.as_the_text_has_it(applied.opened?)
                self.assign(l, b);
                self.assign(lvl, crate::live_scope::LiveBinder { record, ..b });
                self.assumed_where_they_differ(cx.lvl(), st, ty, [a, b])
                self.at.remove(&Rc::as_ptr(&node));
                self.compute_sides_later_over(
                self.decided.push(m);
                self.decided_by(m, true).into(),
                self.def_read(c)?.name.clone(),
                self.def_read(symbol)?.name.clone(),
                self.fill_to(cx, st, el, *depth as usize, false);
                self.fill_to(cx, st, el, d, false);
                self.fill_to(cx, st, el, lvl.0 as usize, true);
                self.functions_in_hand_now_or_before(),
                self.holed_among_these(None, &shown, &[])
                self.hover_text(live.scope(), (depth, t), (&at_sight, None));
                self.in_brackets_if_projected(o.site),
                self.item_spelled(Some(whole), self.whole_name_said(&path), false)
                self.keep_for_its_head(cx, st, (&text, t), names);
                self.level_decided_by(p),
                self.levels.push(p);
                self.levels.push(p);
                self.lin.clone()
                self.metas
                self.metas.zonk_to_show_what_the_kernel_shows(ts, t)
                self.note_level(metas, &antt_terms::level::Level::param(p, 0));
                self.place_of_text(&lines, o.site()),
                self.places_of_goals.insert(self.nf_jobs.len(), kept);
                self.printed_early.push(PrintedEarly {
                self.push(b);
                self.put(el, st, &of_a_goal(), false, (n, t))
                self.ready_to_show(cx, st, None, v, false, &written)
                self.said(&name).to_string(),
                self.said(name)
                self.said_by_the_ways_to(Referent::Sort(its_type), &decl.sorts[sort as usize].name);
                self.say_so_by(&c.forms(self), None, &mut noted);
                self.scope.assign_all(all.iter().map(|(l, b)| (*l, b)));
                self.seen = apart;
                self.seen = seen;
                self.seen,
                self.seen.limit_felt(error::Limit::Steps);
                self.seen.numbered_by_antt(d) || self.seen.is_written_nowhere_here(d)
                self.seen.out_of_reach(&decl.sorts[sort as usize].name)
                self.shown_as.push((*m, n.clone()));
                self.side_jobs.push(job);
                self.step(LinEv::Hide(hidden.chain(turned).collect()))
                self.step(|| LiveStep::FoundAgain(found, faces_bear));
                self.terms.push(m);
                self.the_sides_are(
                self.where_arenas.push(&g.ast);
                Self::surface_name_of(&written, el, Lvl(lvl))
                shadows: Vec::new(),
                shared.or(Some(read))
                shown.and_not_in_scope(std::slice::from_ref(one));
                shown.clone_from(read);
                shown.note_level(&self.metas, l);
                shown: !self.display.hidden.has(Lvl(lvl))
                shown_as: crate::matter::MetaName::shown_as(self.metas.shown(m)),
                shown_as_variables::spelled_alike(self.terms(), self.seen.stack(), both);
                shown_helpers::call_of(seen, helpers, (t, standing))
                shown_terms.clone_from(&read_back.borrow());
                shown_terms.extend(pair_metas.printed.iter().map(|(t, _)| *t));
                shows: Vec::new(),
                side.at = refusal.span;
                side.is_around_the_part = is_around;
                side.part_of_the_goal = Some(Box::new(error::Related::PartLeft(Box::new(part))));
                side.told_beside = side.quoted.len() <= crate::report::BY_SHAPE.width;
                side: Some(NfSide {
                sides: sides_as_data,
                site,
                site,
                Some((.., before)) => before,
                Some((_, by)),
                Some((_, written, over)) => {
                Some((d, _)) => self.holed_among_these(Some(cx), &[], &[d]),
                Some((head, self.k.infer(st, head).ok()?))
                Some((lets.as_written).named_in((ts, &self.metas), st, (read, e.depth), &fit))
                Some((named, head.0, ty))
                Some((None, own.or_else(|| self.seen.definition_met(&it.name))?))
                Some((slot?.0, action.to_string()))
                Some((var(k)?, self.k.lookup(st, n.checked_sub(1 + k)?)?.ty))
                Some(_) => ((self.whole_name_said(&path), false), remedy),
                Some(_) => (k, t),
                Some(_) => (self.whole_name_said(&path), remedy),
                Some(_) => LevelKind::Term,
                Some(at) => return crate::m!["fill the hole at ", at, " first"],
                Some(at) => {
                Some(Form::CofSort) => LevelKind::Cof,
                Some(Form::Interval) => LevelKind::Dim,
                Some(head @ (TypeHead::Definition(..) | TypeHead::Record(_))) => {
                Some(k) => writable.get(k as usize).is_some_and(named),
                Some(kinds) => cx.job_over(self, kinds.clone(), *t, names.clone(), false, &[]),
                Some(MadeFor::AFunction(name)) => Some(name),
                Some(module) if !barred => {
                Some(module) if !barred => {
                Some(name) => crate::names::written(name).into_owned(),
                Some(name) => self.named_bare(&self.terms().name_str(name), None),
                Some(name) => self.step(LinEv::Alias { lvl, name }),
                Some(near) => crate::names::shown(near).into_owned(),
                Some(printer_at(&Place { opened, ..place }))
                Some(rest) => ts.add(Tm::Pi(ts.name("_"), piece, rest)),
                Some(self.of_a_form(Some(cx), Some(name), form))
                Some(self.surface.named_at(l, n, blank)?.filter(|_| shown))
                Some(Solvers::Levels {
                Some(Solvers::NoUniverse {
                Some(Solvers::OutOfScope {
                Some(Solvers::Universe {
                Some(super::Bound {
                Some(t) => self.note_node_at(cx, st, at, (t, pieces), kind, below),
                Some(TypeHead::Whole(..)) => false,
                Some(variable(to, level(from - 1 - free), under))
                SortRef {
                span,
                span,
                span,
                spec,
                spec.level_names = self.metas.level_names(&self.level_names);
                spec.names.unwritable.get(*l as usize) == Some(&false)
                spec: Err(String::new()),
                st,
                stands_for: StandsFor {
                start: at.end,
                stated,
                stated_from: Vec::new(),
                stated_lines: None,
                std::iter::successors(innermost, |above| above.outer.clone())
                std::panic::resume_unwind(Box::new(met));
                stuck.dedup();
                subject: who(*meta),
                subject: who(*meta),
                surface: None,
                surface: self.display.written_by(id, name),
                t = f;
                t,
                t,
                telescope: None,
                telescopes,
                telescopes,
                term,
                term,
                term: Some(Shown::text(g)),
                term: t,
                terms,
                terms.extend(ty.or(line.ty).map(|t| (t, depth)));
                terms.extend(value.or(line.value));
                terms.len()
                text => format!("`{text}`"),
                text if !self.toks.minted && text.rsplit('.').next() == own => text.to_string(),
                text.or_else(|| self.seen.by_a_line(&place, Referent::Sort(its_type)))
                Tm::App(f, Arg::Explicit(it)) if matches!(ast.get(*it), Tm::Head(_)) => {
                Tm::App(of, _) | Tm::Proj(of, _) | Tm::The(_, of) => of,
                Tm::CofAnd(a, b) => work.extend([b, a]),
                Tm::CofSym(d) => out.push(d),
                Tm::CofTop => {}
                Tm::DataTy(s, _) => {
                Tm::Def(d, _) => {
                Tm::Def(next, _) => body = el.seen.def_body_read(next)?.term()?,
                Tm::Def(next, _) => d = next,
                Tm::ExtApp(run) => ts.arg(run, 0),
                Tm::Lam(_, body) | Tm::ILam(_, body) | Tm::CLam(_, body) => {
                Tm::Lam(_, under) | Tm::App(under, _) | Tm::Let(.., under) => body = under,
                Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under) => under,
                Tm::LamP(_, under) => under,
                Tm::RecordTy(..) | Tm::RecTy(_) => return Some(d),
                Tm::RecordTy(record, _) => (self.seen.record_read(record))
                Tm::RecTy(ts.fields(&Vec::from_iter(
                Tm::Var(i) => return depth.checked_sub(1 + i.0),
                to_compute.push((*at, records[*at].fields.len()));
                to_read: None,
                todo.extend(value);
                todo.extend(within);
                told.last_mut().expect("pushed above").0 = noting(&stuck_on);
                told_computed: false,
                too_large.set([whole + 1, sixteenth]);
                too_large.set([whole, sixteenth + 1]);
                too_large: None,
                true => "write the level".to_string(),
                true => (Err(String::new()), spec.ok()),
                true => copier.leaving_the_types_of_lets_to_antt(),
                true => el.metas.zonk_levels_to_show(terms, ty),
                true => format!("({said})"),
                true => full,
                true => goal,
                true => k.lookup(st, n - 1 - l).map(|it| it.ty),
                true => opened.extend(read(st)),
                true => places += 1,
                true => self.zonk_at_the_end(st, None, goal),
                true => shown(this, st, b.ty, lvl),
                true => term.with_every_implicit_written().into(),
                true => Vec::new(),
                true => view(st, ty),
                true => yes = between,
                ts,
                ts.add(Tm::Pi(*name, *domain, rest))
                ty != e.ty
                ty = *value;
                ty.as_str(),
                ty.as_str(),
                ty: "(a pretype)".to_string(),
                ty: None,
                ty: Shown::text(printed.next().expect("a field's type")),
                ty: Some(ty),
                ty: words.to_string(),
                ty_lines: None,
                typed.pairs.extend(there);
                types.push(ty);
                u32::MAX => return None,
                UnderivedWhy::Refused,
                unfolded_lines: None,
                unfolding: Vec::new(),
                unify::Problem::Level { lhs, rhs } => {
                unify::Problem::Sort { meta, level, .. } => {
                unify::Problem::Value { ty, lhs, rhs } => {
                unify::UnifyError::Scope {
                unreachable!("a sealed constant's type is written as a subtype, not {other:?}")
                unreachable: Some(shown.to_string()),
                unwritable,
                use crate::ast::Tm::{Head, Proj, ProjN};
                use crate::matter::clauses::{Beneath, UnwrittenBinder};
                use crate::matter::ShownTerm;
                use unify::NoUniverse as N;
                uses: Vec::new(),
                value = match st.m.view(st.peek(value)) {
                value,
                value: None,
                value_is_spare: spare[lvl],
                value_lines: None,
                values.insert(l, value);
                variable(depth, l, 0),
                variable: (variable, _),
                variables.push(match (*at, writable.get(*at as usize)) {
                variables.push(match (one.blank, one.written_as.as_deref()) {
                variables.push(Unnamed::GivenByAnAction {
                variables.push(Unnamed::HiddenFunction {
                variables.push(Unnamed::InductionHypothesis {
                variables.push(Unnamed::MatchedByTheClauses {
                variables.push(Unnamed::NotLent {
                variables.push(Unnamed::PlaceOfASection {
                View::CofType => EntryKind::Cof,
                View::IType => EntryKind::Dim,
                View::Labeled(tele) if known => break (tele, None),
                View::PrfType(_) => EntryKind::Prf,
                View::Record { id, app } => {
                View::RecTy(tele) if parts => break (tele, None),
                View::SubTy([of, ..]) => ty = of,
                waiting: Vec::new(),
                waits: false,
                waits_for: None,
                waits_for: Some(self.open(b)),
                wants,
                what: Box::new(what),
                when: (e.solved_at).map(|at| self.stretch_of_text(&lines, at)),
                which: Box::new(self.open_by_its_own_origin(m)),
                which: self.open(m),
                which: self.open(m),
                while let Tm::App(f, _) = ts.get(head) {
                while let Tm::Proj(of, _) = terms.get(root) {
                wholes: Default::default(),
                wide: Vec::new(),
                wide_values: Vec::new(),
                words.push((mark, true));
                written().as_deref(),
                written().as_deref(),
                written,
                written.keep_the_place(cx);
                written.put(at, st, depth, t)
                written: &written,
                written: (!text.is_empty()).then(|| self.quoted_as_kept(text)),
                written: c.written_list().clone(),
                written: false,
                Written::AtAPartialType(e) => (
                Written::InAV(e) => (
                Written::Section(e) => (
                Written::Term(e) => (
                Written::TermsAnd(ts, more) => match more {
                Written::TubeInAFace(e, _) => (
                written_let[sl.0 as usize] = Some(t);
                {
                {
                {
                {
                {
                {
                {
                {
                {
                {
                {
                {
                | Tm::CLam(_, inside)
                | Tm::ILam(_, inside)
                | Tm::LamP(_, inside)) = ts.get(body)
                |((c, value, call), by_its_call)| match (by_its_call, call) {
                |(lvl, (module, record), left_out)| crate::report::RecordInScope {
                |it: &&str| !(self.seen).means_something_of_the_declaration(&place, first(it));
                |l: u32| (in_hand.iter()).any(|f| f.0.0 == l && is_a_variable_of(f, st, &c.cx));
                |names, floor, (hidden, written)| {
                |names, floor, beside| pens.copy(names, floor, beside, t),
                || !next.is_some_and(|c| crate::token::is_name_char(c) && !matches!(c, '⟩' | ']'))
                || (cx.is_none() && self.seen.the_group_binds(text))
                || (fields.get(k + 1)).is_some_and(|next| next.1.len() > labels.len());
                || display_name_taken(self.seen, name)
                || it.edit.starts_with(self.written_at(it.at)) && arguments.contains(&it.at);
                || kept_from_an_unwritable_binder(self.seen, &here, name);
                || self.said_by_the_ways_to(item, name).is_a_mark())
                || variables.iter().any(|n| **n == *text)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if lifts.named_in(ts, &roots) {
                } else if lvl as u32 >= of_the_blocks
                } else if mentioned {
                } else if mentioned {
                } else {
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
                })
                })
                })
                })
                })
                })
                })
                })
                }))
                }));
                }));
                }),
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
                });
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
            !(self.seen.short(name).ends_with(text) && text.ends_with(own) && own.contains('.'))
            !bound(&text) && !bound(first)
            !bound(text) && !bound(first)
            !ElabError::new(c.kind.clone(), c.site, String::new()).is_a_last_word_on_the_text()
            !Shown::text(crate::message::antt_syntax::term(&term)).cut
            " — to compute this {what} further antt would have to unfold `{stated}`, which does not unfold here{remedy}"
            ")"
            "a text printed for a goal's record was given no place in it"
            "alias of a level not in the context"
            "the `_`".into()
            "the live names' writable binders differ from the surface scope's: {:?} vs {:?}",
            "the live table of `let`s drifted from the context"
            "the names that prints keep live drifted from a fresh replay"
            "use a lemma about {it}, or unfold `K`, if the library has a list `pub unfolding K = …` for {it} (this module may not unfold {it} by name: not marked `unfoldable`)"
            "write the level arguments of what is written there, or an `elim`'s motive, `elim e as (λ _. Type ℓ) [ … ]`".to_string()
            && !([&self.ast].into_iter().chain(&self.where_arenas))
            && !alike_by_a_fold
            && !id.is_inserted()
            && !self.a_refusal_is_noted()
            && !self.modules.blocks.is_empty();
            && (directory.global_of_sort(sort)).is_some_and(|row| directory.all_capitals(row, name))
            && (self.seen.con_shares_its_name(c)
            && (self.woken_failures.is_empty() && self.goals.is_empty())
            && (within.is_some() || in_a_print && ats.iter().all(is_a_name))
            && cx.slot(id).is_some()
            && depth as usize <= self.scope.depth()
            && kind_of(st, *v) == LevelKind::Term
            && let Some((index, ty)) = cx.local(st, id)
            && let Some(data) = self.data_read(sort.data)
            && let Some(decl) = self.data_read(c.data)
            && said.as_str().len() > self.seen.short(whole).len()
            && self.may_be_a_misspelling(tok)
            && self.of_one_head(*one, *other)
            && self.toks.generated(tok).is_none_or(|(_, made)| made.given)
            && termmap::size_at_most(self.terms(), t, SHOWN_STEPS as usize).is_none()
            &asked,
            &crate::live_scope::LiveScope<'_>,
            &Display,
            &meta::LiveLets,
            &mut under_goals,
            &mut |st, c, hole| {
            &mut |st, e| {
            &mut |st, e| {
            &pens.copier,
            &Self,
            &self.level_names,
            &self.seen,
            &unnamed,
            &|item| self.item_to_write(item),
            &|origin| self.head_to_write(origin),
            (!open(ty)).then_some(ty)
            (&of_holes, self.in_a_trial || !self.woken_failures.is_empty()),
            ((t, out_of_scope, beside, written), binders, levels)
            (*lvl, self.name_in_hand(*tok), *its, telescope)
            (*lvl, self.name_in_hand(*tok), *its, telescope)
            (0..fields.len())
            (0..n as usize)
            (0..n as usize).all(|l| scope.writable(l) == writable[l].is_some()),
            (0..n)
            (0..self.k.lvl().0)
            (a, b, stand_for, level_places)
            (all.filter(|_| !in_a_face)).map(|t| as_written(&self.show_tm(cx, st, t).print()));
            (anew.unwrap_or(face).value, depth)
            (asked.forms(self, el)).put(el, put, is, crate::report::GOAL_PRINT_CAP)
            (cx.surface.innermost_first_by_id().into_iter())
            (el.amb.opaque_fns.iter()).any(|f| f.1.0 == l && !hidden(&shown(f)))
            (filled, anew)
            (form.1.iter().cloned()).map(|definition| error::Related::Abstract { definition });
            (head, applied) = (f, applied + 1);
            (head, given) = (self.head_behind(d)?, Vec::new());
            (job.side.iter_mut()).for_each(|side| side.whole = *texts[0].0.print() == *quoted);
            (jobs.iter().filter_map(|job| job.side.as_ref()))
            (jobs[made[&value]].side.iter_mut()).for_each(|side| side.of_hovers.push(entered));
            (kept.iter_mut().zip(as_kept.0)).for_each(|(t, was)| **t = was);
            (leaf.in_private.borrow().iter())
            (leaf.parts.borrow().iter())
            (line.as_ref()).is_some_and(|l| l.ty.is_none() && l.value.is_none() && !l.unnamed)
            (line.shown).then(|| ty.into_iter().chain(value).collect())
            (line.ty.or(line.begins).into_iter()).for_each(|t| note(t, n, &mut fresh));
            (named, out_of_scope, beside.clone(), written)
            (names, meta::LiveLets::sharing(&cx.postponed.readings))
            (None, _) => error::Legend::default(),
            (now != self.display.gives_way(l, name, here)).then_some((l, Some(now)))
            (place_of(c), here)
            (printed.match_indices(name))
            (Rc::make_mut(&mut cx.display).no_entry).push((id, name, self.lvl().0));
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
            (refusal.message.found().iter())
            (s, names, cut)
            (self.assumed.iter()).partition(|(t, _)| symbols_of(terms, *t).is_some());
            (self.goals.iter_mut().filter(|g| g.unreachable.is_none()))
            (self.metas).blanks_bound_once(ts, st, kept, t, &over)
            (self.seen.at_place(self.seen.copier(), place))
            (self.seen.parts_of_the_goal().iter())
            (self.stuck_on(cx, st, ty)).and_then(|d| Some((d, self.def_read(d)?.name.to_string())))
            (self.terms()).for_each_reachable(&shown_terms, |_, node| {
            (self.written.in_private.borrow_mut()).push((l, part, here.0));
            (shown, names)
            (shown_as.iter())
            (Some(why), places) => error::Legend::of(
            (st.var_lvl(value) == Some(Lvl(level))).then_some(name)
            (text, shown)
            (Tm::DataTy(s, _), Tm::DataTy(t, _)) => s == t,
            (Tm::Def(c, _), Tm::Def(d, _)) => c == d,
            (Tm::RecordTy(r, _), Tm::RecordTy(s, _)) => r == s,
            (types.iter()).any(|t| written_out(*t, &nodes) > SHOWN_STEPS)
            (Vec::from_iter(implicit), ty)
            (written.forms.get()).map_or(t, |forms| forms.put(el, (depth, t), is, cap))
            (x, y) => std::mem::discriminant(&x) == std::mem::discriminant(&y),
            )
            )
            )
            )
            )
            )
            )
            )
            )
            ) = (&mut e, pair_metas.printed.first())
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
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
            *depth += i32::from(c == '(') - i32::from(c == ')');
            *depth = as_kept.1;
            *self = LiveNames::new(levels, el.seen, el.brought_here(), steps);
            *text = match std::mem::replace(text, Part::Words("".into())) {
            *written |= listed;
            + (toks[first..].iter())
            ..bound
            ..cx
            ..cx.clone()
            ..Default::default()
            ..el.place()
            ..el.place()
            ..label
            ..self
            ..self.bind_hidden(st, name, ty)
            ..self.clone()
            ..self.clone()
            ..self.clone()
            ..self.clone()
            ..self.clone()
            ..self.clone()
            ..self.clone()
            ..self.clone()
            ..self.place()
            ..Self::of_values(env)
            .about(m)
            .any(|t| el.metas.holds_any_metavariable(terms, t));
            .any(|t| el.metas.holds_any_metavariable(terms, t));
            .as_ref()
            .assumed
            .chain((cx.into_iter()).flat_map(|cx| cx.reach().bound_with_no_entry()))
            .chain(bound[bound_before..].iter().map(|it| it.plain))
            .chain(fields.iter().map(|(.., ty)| *ty))
            .chain(lets_read.iter().map(|it| it.0))
            .chain(lines.iter().filter(|l| l.shown).flat_map(|l| {
            .chain(lines.iter().flat_map(|l| l.ty))
            .chain(more.iter().flatten().copied())
            .chain(other_lines.into_iter().rev().take(MOST_FIELDS))
            .chain(record.beside.iter().copied())
            .chain(record.faces.iter().map(face_shown))
            .chain(self.functions_in_hand())
            .chain(values_shown.iter().map(|face| face.value))
            .clone()
            .cloned()
            .cloned()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .cons(id, Some((lvl, name, elaborated.definition)));
            .count();
            .expect("a scoped variable has a surface slot")?;
            .expect("a scoped variable is bound in the context")
            .filter(move |it| (it.strip_prefix(name)).is_some_and(|rest| rest.starts_with('.')))
            .filter(written)
            .filter(|&l| in_scope[l] && !scope.shown(l))
            .filter(|&m| of_a_guess(&metas.entry(m).origin));
            .filter(|((start, end), _)| *start <= at.start && at.end <= *end)
            .filter(|(_, l)| matches!(l.too_large, Some((false, _))))
            .filter(|(_, line)| line.value.is_none())
            .filter(|(_, waits_for)| !waits_for.is_empty())
            .filter(|(id, _)| id.is_generated())
            .filter(|(l, line)| {
            .filter(|(name, ..)| named.iter().any(|(_, l)| *l == name.0))
            .filter(|(pair, _)| pair.through(ts, depth).is_none_or(|name| name < end))
            .filter(|(spec, l, ty)| {
            .filter(|_| !self.unfolds_here(cx, def, true))
            .filter(|_| lets.is_some())
            .filter(|_| site.start < site.end);
            .filter(|at| !record.lines[*at].if_mentioned)
            .filter(|function| is_a_variable_of(function, st, cx))
            .filter(|it| !matches!(self.terms().get(it.term), Tm::Var(_) | Tm::Lit(_)))
            .filter(|it| it.a_part.is_none())
            .filter(|l| !self.display.matched.has(Lvl(*l)))
            .filter(|l| d.unnamed.add(*l))
            .filter(|l| entries[*l as usize].definition.is_some())
            .filter(|l| l.shown)
            .filter(|l| names.unwritable.get(*l as usize) == Some(&false))
            .filter(|m| met.insert(shown.name_of(&self.metas.numbers(), **m)))
            .filter(|one| !self.unnamed_hyps.contains(&one.name))
            .filter(|one| {
            .filter_map(|(id, slot)| Some((slot?.0.0, id)))
            .filter_map(|(id, slot)| {
            .filter_map(|(l, line)| Some((l, line.ty?)))
            .filter_map(|(l, value)| Some((moved_down(terms, (*value)?, n - l)?, *l)))
            .filter_map(|(name, l)| Some(((*name)?, l)))
            .filter_map(|face| {
            .filter_map(|job| job.spec.as_ref().ok().or(job.side.as_ref()?.over.as_ref()));
            .filter_map(|l| Some((l.value?.0, through_lets(l.ty?))))
            .find(|(at, _)| *at == lvl);
            .find(|(l, n, _)| *l == lvl && &*terms.name_str(*n) != "_")
            .find(|(x, _)| *x == m)
            .find_map(|term| term.nodes().find_map(constant)))
            .finds(at.unwrap_or(fallback), |whose| {
            .flat_map(|(module, names)| {
            .flat_map(|ast| ast.guests().iter().map(|it| (ast.tree(), it))))
            .flat_map(|cx| cx.writable(self).into_iter().flatten())
            .flat_map(|it| &it.these.levels);
            .flat_map(|leaf| leaf.opened.borrow().clone())
            .flat_map(|leaf| leaf.wholes.borrow().clone())
            .flat_map(|part| match part {
            .flat_map(|spec| spec.types.iter().map(move |&(ty, l)| (spec, l, ty)))
            .flatten()
            .for_each(|(t, d)| note(t, d, &mut fresh));
            .for_each(|t| note(t, n, &mut fresh));
            .get(site.end as usize..)
            .hypotheses
            .into_iter()
            .into_iter()
            .into_iter();
            .is_some_and(|(first, _)| self.seen.hides_a_library(&self.place(), first));
            .is_some_and(|field| field.starts_with(|c: char| !c.is_whitespace()))
            .is_some_and(|q| matches!(&*q.borrow(), Some(Deciding::Finished(_))))
            .is_some_and(|row| self.shut_in(d, row.name, row.unfoldable).is_some());
            .iter()
            .iter()
            .iter()
            .iter()
            .k
            .limited_by(limit)
            .lookup(st, i.0)
            .map(
            .map(
            .map(antt_terms::syntax::MetaId)
            .map(std::cell::RefCell::new);
            .map(|&(face, at)| crate::elab::termmap::shifted(ts, face, 0, depth - at));
            .map(|&m| &metas.root_of(metas.entry(m)).origin)
            .map(|&m| metas.root_of(metas.entry(m)).origin.site())
            .map(|((name, labels, implicit), of, _)| {
            .map(|(_, l, ty)| (l, ty))
            .map(|(_, n, _)| n)
            .map(|(_, value, call)| {
            .map(|(_, written, over)| crate::elab::termmap::shifted(ts, written, 0, n - over));
            .map(|(k, (lvl, ..))| {
            .map(|(k, name)| (*name, kind(k)))
            .map(|(k, t)| match e.limit {
            .map(|(lvl, _)| lvl)
            .map(|(lvl, _, _, telescope)| (*lvl, telescope.clone())),
            .map(|(name, value, over)| (name.0, (value, over)))
            .map(|(term, against)| antt_text::copy::Held {
            .map(|(written, entry)| written.is_some() || entry.definition.is_some())
            .map(|def| error::Related::Abstract {
            .map(|f| f.0)
            .map(|i| cx.k.lookup(st, i).expect("a variable of the context").name)
            .map(|lets| meta::LetsAsWritten::of(self, st, &el.metas, &|l| lets.has(l)))
            .map(|l| !self.display.unnamed.has(Lvl(l)) && !self.display.left_behind.has(Lvl(l)))
            .map(|l| by_level.remove(l).expect("a line for each shown binder"))
            .map(|l| {
            .map(|now| format!(" (since solved to `{now}`)"))
            .map(|n| self.terms().name_str(n))
            .map(|one| one.map(|t| (t, texts.next().expect("a text for each term").0)))
            .map(|origin| (origin.site(), origin.describe()))
            .map(|shown_as| error::Related::NotInScope {
            .map(|side| side.quoted.clone())
            .map(|v| {
            .map_err(|so_far| (crate::message::words(NOT_SHOWN), Some(so_far)))?;
            .map_or(cx.k.lvl().0, |kinds| kinds.len() as u32);
            .map_or_else(Default::default, |said| error::Legend::of(said, Vec::new()));
            .map_or_else(Vec::new, |((_, t), names)| {
            .map_or_else(|| numbers.shown(m.0), |(_, n)| n.to_string())
            .min_by_key(|((start, end), _)| end - start);
            .naming_local_functions(None)
            .nested_actions(el)
            .noted(at, st)
            .numbering_the_metavariables(el.metas.numbers());
            .numbering_the_metavariables(self.metas.numbers());
            .or_else(|| self.display.a_hosts_own(lvl))
            .or_else(|| self.nested_action_at(el, lvl).map(MadeFor::AnAction))
            .partition(|it| it.quoted.len() > crate::report::BY_SHAPE.width);
            .print_prefixes(&printer, &reqs, &mentioned, &mut listed)
            .retain(|&l| named.get(l as usize) == Some(&None) && !self.display.hidden.has(Lvl(l)));
            .rev()
            .rev()
            .sealed_as(def)
            .seen
            .slot(ix)
            .src
            .surface
            .take(asker.bound.len())
            .take(lacks_before);
            .take_while(|(held, its)| held.0 == its.0 && held.1 <= keep)
            .take_while(|_| !sites.is_empty())
            .terms
            .then(|| anew.into_iter().flatten().collect());
            .then(|| moved(t, [over, depth], &|l| levels[l as usize]))?;
            .ty;
            .typing_a_lambda_by_its_place()
            .typing_a_lambda_by_its_place()
            .unwrap_or_default();
            .unwrap_or_else(|| self.module_prefix_of(gl).map_or(0, |it| it.1))
            .unzip();
            .whole_where_taken(self.toks.declared(self.src, tok)))
            .with_no_plain_copy()
            .with_related(vec![self.place_of(m)])
            .writing_a_blank_for_a_level_that_is_read_blank_by_blank();
            .writing_a_blank_for_a_level_that_is_read_blank_by_blank();
            .zip(&lines)
            .zip(&lines)
            .zip(went_under.get(of_the_asker..))
            // (`record { f = t.f; … }` is told as `t`, if the kernel takes `t` at the blank's type)
            // (`stuck_on` has forced it: a definition with holes stands at its head by its signature)
            // (a `Kernel` step at the empty context with nothing before it brings no entry, only what its branch assumes.
            // (A `let`'s slot holds its value, and the rebuild defines it. One that holds the constant of an `unfold … in` is a variable there.)
            // (a blank's two lines ask one after the other)
            // (a boundary obligation is told in its maker's words below, without the pair)
            // (a case's own term serves that case alone, so there the names come first)
            // (a constructor's implicit field is written like a function's implicit argument: after
            // (a definition without its value would be read as a variable, so it stays unknown)
            // (a field whose own fields follow is shown as stated)
            // (a fresh `postponed`)
            // (A function whose clauses are being read, and which stands as a variable meanwhile ([`AmbientShared::opaque_fns`]): the text writes it by its own name, so only a nearer binder of that spelling
            // (a function's body)
            // (a generated name is no name to write the variable by: it keeps the one it is shown by)
            // (A head that is no item: a function whose clauses are being read, say, in a recursive call. Its own name is written; in brackets, as an item's is, if it is spelled like a part
            // (a hypothesis `[φ]` written variable-first like the faces beside it)
            // (a kernel context shallower than its lineage says: nothing builds one; start over
            // (a leaf counts too, so that a long chain of leaves with little in each ends the search as well)
            // (a limit that is met while the others are worded leaves the first as the declaration's refusal)
            // (a match defines opened names, so their types alone would bind them as variables)
            // (A message prints such a term up to the first part that was not reached: `message::antt_syntax::part`. A report does not list a copy that holds such a part
            // (A name of `names` has no value shown. Of a hypothesis's name, `(xs → h)`, the definition is `hxs n Prim.refl`: `h : ℕ`.)
            // (a new name does not help within a binder group's type, and seldom with what an `elim` matches on)
            // (a note holds strings)
            // (a piece is a graph)
            // (A read-back goes few steps past its grant. The evaluation that a call asks for is not held to it.)
            // (a reader of the advice alone cannot tell which one is meant, unless it has the place)
            // (a record type with no name goes by the definition that states it)
            // (A run for the editor that stops is made again without its records. The other limits are not the task's own counts.)
            // (a searched type of which a part is quoted does not compute that part)
            // (a text that is cut does not tell which of two terms that begin alike it is)
            // (a type that is plainly its own normal form has had no filling in: a level metavariable may stand in it)
            // (a variable by the name that the pair shows it under)
            // (A variable's type only lets a face fire. One that cannot be filled in, or is still open, is left out.)
            // (a written `_` and a hole are said to be that, where they are written; what the elaborator inferred is described and said to be introduced there)
            // (about a metavariable that IS solved, and kept for that: with its value in place the two sides print alike, and this is the one thing that tells them apart)
            // (Also where a nearer binder of its spelling hides the function: it is then shown under another name, and the goal or the refusal says which function that is.)
            // (an `abbrev` with a line has the line's symbols for its face, and those are other definitions')
            // (an earlier field of the record that is being declared, or the function being defined: its type is shown with plain binders)
            // (an editor is told at each hole too)
            // (an empty reason: not computed, and nothing to be said)
            // (and so on behind the parent, whose fields are written as the variable's own)
            // (as a clause: it is taken apart here, and what is said of the definitions shown is added below)
            // (as the task ends: a solution may bring a level metavariable that was made after the hole was met)
            // (behind a mark nothing can be written; a module may still pass the constructor itself on)
            // (both or none, since the two texts are compared)
            // (by what was told before the binder was made; what is told later is a later step's to apply)
            // (called for the related place that it adds to `places`; the words are the finding's)
            // (every node is checked to depth 300, and every 997th beyond it, because a fresh
            // (first what was noted where all its variables stand: it says to the letter what the text here has written)
            // (if either printing is cut or long the two are not compared: they may have had different bounds)
            // (If nothing is hidden, each argument still is its first binder, and counts as told there. So no step is wanted, which could move the count of steps.)
            // (likewise set: the blanks that belong to the hole; a hole that is reported once for each branch has them under the first)
            // (nested assumptions hold together: a conjunction; equations variable-first, as
            // (no further than a shown term's own grant in all. What is not read is not put)
            // (nor is a part of a side computed there, if either side of that refusal mentions such a constant)
            // (not the hole's own place)
            // (Nothing is said of an induction hypothesis that no pattern has named: the text has no place to name it, and a late refusal says nothing of one either.)
            // (nothing to fill in: no step is spent on it)
            // (of a form that takes no level argument)
            // (of a hypothesis that no pattern names only whose it is can be said, as of the kernel's words)
            // (of a type that is too large, the beginning)
            // (of the failures, the first alone gets jobs)
            // (one round for each link of a chain of such definitions)
            // (Sides that get no job, as under a face or a bound dimension, ask for what their values are stuck on. That is sought in the second run too, if they show a definition.)
            // (so too one whose plain text would be cut, if that makes it whole)
            // (solved outright — not merely pruned or split into a fresh metavariable that is
            // (taken only now: a tactic may catch the end of its steps and go on)
            // (taken out again only where it is about a native operation and the note under the refusal says the same)
            // (the `let`s that it names are evaluated with it)
            // (the asker then prints what it has by itself)
            // (the beginning of a type that is too large stands in the line's note, and the record has no type for the line)
            // (The binders that conversion went under on its way to the pair, if one of them stands in the pair. No text binds any of them where the refusal stands, so it says
            // (the constant of an `unfold … in` that a blank was solved with does not stand in the source)
            // (the decided `_` behind the pair's two sides, for the wordings that print `pair`:
            // (the finding, once it is known what is said after the remark on the wait: it is made twice, below)
            // (the first text goes: its bytes are room again)
            // (the goal's own lines have found it too large: not paid for again)
            // (the legible read-back has looked through every solved metavariable; this one keeps
            // (the level of a part of a refined type metavariable, or that at which a hole stands for a type: decided where that one is)
            // (The message opens by saying where its two sides first differ as printed. These are the two sides that clause is made of, each as the part that the sentence shows it
            // (the names this print settles stay in the scope, so that they can be read)
            // (the printer writes a space where it stops: one byte less, and the text keeps the bound)
            // (the same requirement reached twice — a type's face repeated by an enclosing
            // (the solution's body in the place of the type's)
            // (the steps come newest first: were a level ever bound twice, the newer step would be the entry's)
            // (the terms that the message shows, for what is said of their definitions below)
            // (the text can write a blank only whole)
            // (the text has no place to name it: the advice for a variable that a clause passes over does not fit)
            // (the two sides of a comparison of values as the message quotes them)
            // (the types of fields and lines were kept only if they hold no metavariable, and variables hold none)
            // (the zonk is counted in the task's steps — one per node of the graph that it walks, when any
            // (The zonk is counted in the task's steps, as a goal's is. The term is printed and dropped, so shared parts are kept shared: written out as a
            // (those go first that no refusal holds any more; of the others the first and the last stay)
            // (Too large to write out as a tree, with the written `let`s named too. It is read as the hole's placeholder has it read, with each part that stands at
            // (two constructors that share a name share their whole name, by which the ways to write it go)
            // (uncounted: the walk is bounded by the nodes of a term that has just been read back)
            // (what a nested action of a `do` statement gave)
            // (what each metavariable shown stands for, except those the reason has named: their
            // (What follows a qualifier for a module above the item's own goes down through modules, and a `mod` line on the way may be private: asked as for a term.)
            // (what is computed of it later is shown beside it: so it too has what the text writes put for what it cannot write)
            // (what is named is NECESSARY, and may not be enough: the term can wait for more than one
            // (what is still open stands in such a term's normal form)
            // (what stands for a written term is no blank)
            // (what the place shares with the item is not written behind a name of this module's)
            // (what the text writes there and the telescope leaves out, a `let` above all, holds its name too)
            // (where the patterns name a marked definition, a variable of an empty record type that no text can name has a line only if something mentions it)
            // (with the notes on definitions that have holes or do not unfold here, of the terms that the message shows alone: they cost no step, so they are part of what is kept below)
            // a written `let`'s value is its term as written (kept on its surface slot: reading
            // among its terms. Where the print's cap comes first the copy holds none, and is listed as any term that the printer has cut.)
            // as a later one that it has been equated with: such a type is left out.
            // by; none for a universe's pair, of which nothing is said.)
            // constraint keeps its branch, not the faces as terms, so a later task could not assume what was assumed since.
            // faces are written)
            // from the facts alone rather than guess)
            // holds its solution)
            // into the first term.
            // itself still open: then the sides still show a metavariable and the reason speaks
            // looked for only when the solver gave no reason: with a reason the clause is written
            // message's print also depends on which bodies the task has read, [`Self::hover_place`].)
            // metavariable was solved; a refusal here costs this goal its normal form, not the declaration)
            // of an operator.)
            // once. Only where the message quotes the pair, and where the comparison was made in this context's own branch: the
            // One that is too large to show is left out too: a type here only lets a face fire.
            // operator applied in operator form, `x ∷ xs`)
            // places are already in `places`)
            // Read in this context, then moved down to the variable's own. Under the faces assumed since, a dimension may read
            // reason has not named
            // replay costs the whole context. A text the cap cut is not compared: the replay reads
            // several places bound once by a `let`. The computed form is then made of that term.)
            // so the two may name a hidden binder differently. The replay prints at the hover's own place, so that only the names can differ: a
            // something the reader can see; then what each unsolved `?N` shown stands for that the
            // system's — is listed once)
            // takes it out of scope.)
            // text can write ([`Self::read_back_for_a_hover`]). A solution's term holds their calls as they were made. If that takes too many steps, the solutions are put
            // that the pair stands beneath them.)
            // the decided placeholders as metavariables, so each appears where the value shown
            // the fields that come before it, and with the constructor first when it is an
            // The symbols of an `unfolding` line come in this way, §4.14)
            // the value back would inline every earlier `let` it mentions)
            // The values are read back anew, now that more is solved: so what a solution holds is read as all else in a hover's type is, through the names that no
            // the whole term for the hidden binders it mentions, the cut print only what it shows,
            // thing, and one is kept. So "until then antt cannot tell", and not "then it can")
            // to it)
            // tree, a solution can take the run to the task's limit, which costs the declaration all its types.)
            // two sides, where conversion had stopped to wait. A constraint keeps no `Cx`, so a variable that hides the name is not seen.
            // What the two sides are stuck on is sought in a second run of the task, as in [`Self::noting_what_has_holes`]. What is compared once more is the constraint's own
            // What the two sides compute to, and what stands between them, is asked after the task as for a comparison that failed at
            // with the reason recorded when the retried comparison failed, if it still speaks to
            // without them, so that no read-back is added)
            /// anonymous, and named only because something shown mentions it
            /// Its type, or else (`true`) its value, took more than so many steps to write out: the line says so, and the rest of the goal is shown.
            /// of a line whose type is too large: [`the_beginning_of`] the type. It is printed, and what it mentions has a line; nothing else is done with it
            /// shown only because something shown mentions it
            /// the value's term and the depth it is scoped at
            [*one, *other] =
            [.., open, label, eq] if eq.kind == K::Rw(Rw::Eq) => {
            [.., open] => matches!(open.kind, K::LBrace | K::LInstance),
            [] => false,
            [one, other] = [one, other].map(Part::with_every_implicit_written);
            ];
            _ => "determine it first".to_string(),
            _ => ((self.whole_name_said(&name), false), remedy),
            _ => (self.whole_name_said(&name), remedy),
            _ => (String::new(), t),
            _ => before,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return antt_text::copy::record_head(terms, body),
            _ => return None,
            _ => return None,
            _ => return None,
            _ => return None,
            _ => return None,
            _ => return None,
            _ => return self.said(name),
            _ => Said::ready(self.whole_name_said(name)),
            _ => self.item_spelled(Some(whole), self.whole_name_said(whole), false),
            _ => self.label_named(self.text(tok)),
            _ => self.source_of(t),
            _ => self.span(texts[0]),
            _ => Some(Span {
            _ => t,
            _ => true,
            _ => {
            _ if a_function != Some(true) => None,
            _ if let Some(near) = near => crate::report::near_a_constructor_note(
            _ if mentioned => "determine that first".to_string(),
            _ if ty.is_a_mark() => crate::report::like_a_constructor_note_out_of_reach(
            a_form = a_form || matches!(node, Tm::Def(d, _) if self.a_forms_type(d).is_some());
            a_hole_in_the_group: false,
            a_part: !std::ptr::eq(own, root),
            a_part: None,
            a_part: None,
            a_part: None,
            a_part: None,
            a_trial_unfolds: (could_unfold.iter().filter_map(|d| self.def_read(*d)))
            a_trial_unfolds_it: !barred,
            about,
            about,
            about,
            about,
            about: About::Head(self.ast.tree(), e),
            about: About::Name(tok),
            about: About::Node(self.ast.tree(), e),
            About::Node(_, e) => {
            age: 0,
            ahead_of_an_elim: Map::default(),
            alike: &alike,
            all.extend(made.reach.bound_with_no_entry());
            all.push(match o {
            all.push(Shown::Level { level });
            amb: Ambient::default(),
            ambient: el.ambient_at(self),
            ambient: record.ambient.clone(),
            among(&self.declared) && !among(&self.where_names) && free()
            anew.to_read = Some(self.to_read((&recorded, types), anew));
            anon: bool,
            anon: false,
            answer
            antt_text::copy::Held {
            any && read_again::is_small(ts, *t)
            applied: Vec::new(),
            applied_only: false,
            Arc::ptr_eq(&it.opened, self.opened_here())
            arenas: Vec::new(),
            arguments
            arguments_of_patterns: Vec::new(),
            around: self.surface.clone(),
            as_built,
            as_data: None,
            asked.borrow_mut().insert(name.into(), answer);
            asked.forms(self, el).put(el, put, is, cap)
            asked.put_in_a_record(at, st, term, is)
            asked: None,
            asked: Some(TermNoted {
            assumed,
            assumed,
            assumed: record.assumed.clone(),
            assumed: self.assumed.clone(),
            assumed: self.assumed.clone(),
            assumed: self.assumed.clone(),
            assumed: self.assumed.clone(),
            assumed: self.assumed.clone(),
            assumed: self.assumed.clone(),
            assumed: self.assumed.clone(),
            assumed: self.assumed.clone(),
            assumed: self.assumed.clone(),
            assumed: Vec::new(),
            assumed: Vec::new(),
            ast,
            at = l.parent.as_deref();
            at = leaf.outer.as_deref();
            at,
            at,
            at,
            at,
            at,
            at.holds_in(self.src) && !self.src[..at.start as usize].trim_end().ends_with('(')
            at.seen.limit_felt(error::Limit::Steps);
            at: guest.at,
            at: legend.site,
            at: legend.site,
            at: Map::default(),
            at: self.metas.entry(m).origin.site(),
            at: self.place_of_text(lines, legend.site),
            at: self.place_of_the_token(*at),
            AtSight::Data(sort) => return Some(sort),
            AtSight::Folded(d) => d,
            AtSight::Other => return None,
            barred: barred.into_iter().map(of_a_module).collect(),
            becomes,
            beginnings: Default::default(),
            begins: None,
            begins: Option<TmId>,
            behind,
            beneath = st.m.push_on(beneath, mark);
            beneath = st.m.push_on(beneath, name);
            beneath,
            beneath: told.unwrap_or_default(),
            beside,
            beside,
            beside: (extra.iter().copied())
            binders_at_holes: Vec::new(),
            binds,
            block_in_hand: None,
            blocks: self.modules.clone(),
            bodies_read: Default::default(),
            body = match terms.get(body) {
            body_symbols: Default::default(),
            both = self.shown_together(cx, st, None, [expected, actual], decided, true);
            bound,
            boundary,
            BoundIn::AMatch => crate::report::like_a_constructor_note(name, ty.as_str()),
            BoundIn::ATupleOfNames => {
            Box::new(move |t, standing| {
            branch: cx.k.theory().digest(st),
            brief.push(c);
            brought_last: Default::default(),
            by,
            by_a_let: by.is_some(),
            calls_stay: false,
            cannot_be_written: &|level| unwritable.get(level as usize) == Some(&true),
            cases.entry((it.span, it.about)).or_default().insert(case);
            checkpoints: 1,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            closed: std::cell::OnceCell::new(),
            cofibration = Some(shown.join(" ∧ "));
            cofibration,
            comparing: None,
            context,
            context.push(Entry {
            context: self.k.clone(),
            copier: match shared {
            copy: self.amb.in_the_copy,
            crate::elab::shows::derived::free_levels(terms, t, d, &mut |l| {
            crate::elab::shows::derived::free_levels(terms, t, n, &mut |l| {
            crate::elab::shows::matches_sem::forms::constructor_to_write(
            crate::elab::termmap::shifted(ts, t, 0, 2 * n),
            crate::fillings::tree::Walk::over(ts, numbered, named).term(t)
            crate::matter::Added::TheCallCouldNotComputeWith {
            crate::matter::NamedItem::made(Some(&it), None, self.module_said(&it), false)
            crate::matter::Outstanding::HintInPlaceOfAReason,
            crate::matter::Outstanding::WhatAMetavariableStandsFor,
            crate::matter::reason::Clause::NotInScope { variables },
            crate::matter::reason::Reason,
            crate::matter::reason::Waits::AType => "type",
            crate::matter::reason::Waits::AValue => "value",
            crate::matter::ShownTerm,
            crate::message::antt_syntax::parts(crate::matter::reason::in_words(&said).as_slice());
            crate::report::GOAL_PRINT_CAP,
            crate::report::may_be_a_native_operation(&format!("{module}."))
            crate::scope::OpenedFrom::Global(g) => {
            crate::scope::OpenedFrom::Lent
            crate::scope::OpenedFrom::Parameter(k) => {
            crate::span::Placed::Ticket(_) => None,
            crate::token::TokKind::Name => self.named_bare(self.text(tok), None),
            cur = node.parent.clone();
            cut,
            cut: None,
            cut: None,
            cut: None,
            cx,
            cx.blank_that_binds(self.terms(), l)
            cx.lvl().0 > 300 || lets.held().eq(cx.written_lets(st)),
            cx.surface = surface::Surface::noting_names();
            cx: &self.k,
            d.claimed.push(Claimed { name, is, told });
            d.leaves_some_behind |= d.left_behind.add(l);
            d.matched.add(l);
            dead: Vec::new(),
            debug_assert!(
            debug_assert!(
            debug_assert!(
            debug_assert!(
            decided,
            decided.push(Decided {
            decided: metas.decided.clone(),
            decided_as_told: Vec::new(),
            deciding: None,
            declared: self.declared.clone(),
            declared: std::sync::Arc::new([]),
            Default::default();
            Default::default();
            Default::default();
            defined.reverse();
            definition: name.clone(),
            definition: self.item_spelled(Some(&name), stated, a_mark),
            definition: Some(t),
            definitions,
            depth,
            depth,
            depth,
            depth,
            depth: cx.lvl().0,
            depth: n,
            derived::free_levels(at.ts, t, over, &mut |l| {
            derived::free_levels(self.terms(), *t, (depth + k) as u32, &mut |l| {
            derived::free_levels(self.terms(), *t, depth, &mut |l| {
            derived::free_levels(self.terms(), t, depth, &mut |l| {
            derived::free_levels(terms, t, n, &mut |l| named.push(l));
            derived::free_levels(ts, t, over, &mut |l| {
            derived::free_levels(ts, t, over, &mut |l| {
            derived::levels_a_path_is_applied_at(self.terms(), *t, (depth + k) as u32, &mut |l| {
            describe: format!("{}{solved}", legend.whose),
            describe: format!("{}{solved}", legend.whose),
            describe: self.described(m),
            determined: std::cell::Cell::new(false),
            differ: false,
            display: Rc::default(),
            display: Rc::new(d),
            display: Rc::new(d),
            display: Rc::new(d),
            display: Rc::new(d),
            display: Rc::new(d),
            display: Rc::new(d),
            display: Rc::new(display),
            display: self.display.clone(),
            display: self.display.clone(),
            display: self.display.clone(),
            display: self.display.clone(),
            display: self.display.clone(),
            display: self.display.clone(),
            display: self.display.clone(),
            display: self.display.clone(),
            display: self.display.clone(),
            e,
            e.parts().iter().filter_map(|part| match part {
            edit,
            el.around((self, st), (&there, &shared), el.ambient_at(self), terms)
            el.brought_here(),
            el.metas.level_names(&el.level_names),
            el.seen,
            el.seen.printed(*t);
            ElabError::of(span, finding)
            elaborated,
            eliminated_after: &|sort| {
            else {
            enclosing: sink.replace(Some(noted)),
            end -= 1;
            end: end.map(|end| self.place_of_text(lines, end)),
            entries,
            entries[level as usize].0 = Some(ty);
            entries[line.level as usize] = (ty.filter(|_| value.is_some() || !line.defined), value);
            env: self.env,
            env: Some(env),
            env: Some(self.k.env()),
            env: Some(self.k.env()),
            Err((_, so_far)) => so_far.filter(|_| capped),
            Err((_, Some(_))) if capped => {
            Err((words, _)) => (words, ShownMetas::default()),
            Err((words, _)) => (words, ShownMetas::default(), None),
            Err((words, _)) => Err(words),
            Err(words) => (words.clone(), Few::default()),
            error::beneath_unwritten(&beneath, &mut places);
            ev,
            faces,
            faces: values_shown,
            faces_against: goal.or(record.goal).filter(|_| !faces.is_empty()),
            failed.truncate(1);
            false
            false => !self.seen.is_an_axiom(def),
            false => "",
            false => "…",
            false => any = true,
            false => crate::names::shown(module).into_owned(),
            false => crate::names::shown(name).into_owned(),
            false => error::Legend::default(),
            false => format!(": {}", self.to_unfold("it")),
            false => name,
            false => name,
            false => put,
            false => Remedy::Unfold {
            false => said.naming(asked),
            false => Some(self.written.clone()),
            false => Vec::new(),
            false => Who::TheTree,
            field_types: (!types.is_empty()).then(|| (to_compute, held(types))),
            fields: Vec::new(),
            fields: Vec::new(),
            filled: 0,
            filled: Vec::new(),
            finding(self, crate::matter::ShownTerm::of(&shown), fields, reason)
            fit: &fit,
            fixed |= kind_of(st, it) == LevelKind::Dim && it != Val::dim(l);
            folding_left: written_out::FOLDING_STEPS.into(),
            for (d, _) in line {
            for (l, value) in &values {
            for (name, labels) in o.names.iter().filter(|(_, labels)| !labels.is_empty()) {
            for (node, _) in self.applied.drain(keep..) {
            for (one, _) in entries {
            for (one, shared) in &self.noted(at, st).entries {
            for (one, shared) in entries {
            for (print, mut job) in self.prints_for_a_host.take() {
            for (t, d) in full.chain(extra.iter().copied()) {
            for (text, _) in &mut texts[..of_the_sides] {
            for above in &self.noted(at, st).hypotheses {
            for at in &ats {
            for at in made.at.iter() {
            for at in made.at.iter() {
            for g in clauses.iter().flat_map(|c| &c.where_) {
            for hole in holes.map(|g| g.span) {
            for job in &mut jobs {
            for jobs in jobs.chunk_by_mut(|a, b| whose(a) == whose(b)) {
            for l in named {
            for label in labels {
            for lvl in 0..depth {
            for nearest_first in [true, false].into_iter().filter(|_| writable) {
            for one in asks() {
            for w in leaf.noted.borrow().iter().rev() {
            for_a_note.set(false);
            for_a_note.set(true);
            form: metas.form.clone(),
            Form::Call(d, _, all) | Form::Rigid(d, _, all) => (&items.def(st.def(d))?.name, all),
            Form::Call(d, lv, args) | Form::Rigid(d, lv, args) => (Node::Def(d, lv.levels()), args),
            Form::Con(c, all) => (&items.data(st.con(c).data)?.con(st.con(c)).name, all),
            Form::Con(c, fields) => {
            Form::Data(d, sort, _, all) => {
            Form::Data(d, sort, lv, args) => (Node::Data(d, sort, lv.levels()), args),
            Form::Pi(..) | Form::RecTy(..) | Form::Ext(..) => {
            Form::Record(r, lv, args) => (Node::Record(r, lv.levels()), args),
            Form::Record(record, _, all) => (&items.record(RecordId(id(record.0)))?.name, all),
            Form::Sub(a, ..) => return Some(part(a)),
            format!(
            format!(
            format!(
            format!(
            format!(" (since solved to `{now}`)")
            format!("a part of {}", self.describes(root))
            found.insert(l, ty);
            functions,
            g.decides = Vec::new();
            g.waiting = (sites.iter())
            gathers: Gather::Nothing,
            given.push(a);
            gives_way: written.is_none() && cx.display.gives_way(Lvl(lvl), plain, Lvl(lvl)),
            goal,
            goal,
            goal,
            goal.iter()
            goal: 0,
            goal: goal_shown,
            goal: usize::MAX,
            goal_tm: goal_tm.map(|t| {
            goals: Vec::new(),
            goals_kept: None,
            head = f;
            Head::FromOutside(_) | Head::Con(_) | Head::Where(_) | Head::Local(_) => 0,
            Head::Global(g, passes) => self.parameters_passed(&self.seen.row(*g), passes),
            Head::Sibling(_) => self.modules.params(),
            held: Vec::new(),
            helpers: Default::default(),
            helpers_bodies: Default::default(),
            hidden: false,
            hint,
            hint: words,
            hovers_asked_for: Default::default(),
            i.cut = cut;
            i.names = names_in(noted, &e.reach);
            i.ty = text;
            idle: Default::default(),
            if !(refusal.related).contains(&error::Related::NotInScope { name })
            if !all.contains(&l) {
            if !asked.put_as_built(at, st, (cx.k.lvl().0, t)).1 {
            if !behind.is_a_mark() {
            if !boundary.contains(&f) {
            if !declared.is_some_and(|id| el.field_is_hidden(id, k)) {
            if !e.open && e.to_read.is_none() {
            if !its_fields_follow && let Some(ty) = if_closed(*ty) {
            if !line.shown {
            if !line.shown || writable[lvl as usize].is_none() || line.value.is_some() {
            if !made.contains_key(&value) {
            if !matches!(&*last, Some((of, _)) if std::ptr::eq(*of, root)) {
            if !members.contains(&own.strip_prefix(home)?) || members.len() < 2 {
            if !record.open {
            if !self.decided.contains(&m) {
            if !self.levels.contains(&p) {
            if !self.shown_as.iter().any(|(x, _)| x == m) {
            if !self.terms.contains(&m) {
            if !there.is_empty()
            if !tight {
            if !told.insert(m) || matches!(metas.entry(m).origin, meta::Origin::Guarded { .. }) {
            if *found != *self.scope.found_again || faces_bear != self.scope.faces_bear {
            if again || (cfg!(debug_assertions) && self.info.len().is_multiple_of(7)) {
            if anew {
            if b.waits
            if by_a_line.is_some() || !row.module.take(passes) {
            if by_number {
            if c.about.is_none() {
            if c.about.is_some() && matches!(c.problem, unify::Problem::Value { .. }) {
            if c.kind != ElabErrorKind::BoundaryMismatch {
            if filled.is_err() {
            if holds_a_metavariable {
            if instances.contains(&Lvl(lvl)) {
            if it.edit != "▢" && (self.a_projection_follows(it.at) || of_an_argument()) {
            if job.asked.as_mut().is_some_and(filled_in) {
            if job.asked.is_some() {
            if k == longs
            if kept.len() == KEPT {
            if let (
            if let (Err(why), Some(t)) = (&job.spec, record.goal)
            if let (Some(entry), Some(ty)) = (context.last(), line.ty.and_then(if_closed))
            if let (Some(lifts), Some(entry), Some((value, _))) =
            if let (Tm::Def(d, _), None) = (node, &found) {
            if let (true, Some((mut value, mut d))) = (lines[lvl].shown, lines[lvl].value) {
            if let (unify::Problem::Value { lhs, rhs, .. }, Some((failure, None)), true) =
            if let antt_terms::error::Part::Term(shown) = part {
            if let LinEv::Bind { lvl, .. } = l.ev
            if let Some(&answer) = asked.borrow().get(name) {
            if let Some(&i) = self.at.get(&Rc::as_ptr(&node)) {
            if let Some((_, x)) = binders.as_ref().and_then(|all| all[lvl as usize]) {
            if let Some((k, lets)) = contexts.get(&nth) {
            if let Some((sl, _, Some(t))) = s
            if let Some((v, d)) = line.value {
            if let Some(against) = goal.map(through_lets) {
            if let Some(anew) = anew {
            if let Some(antt_text::show::Spelling::OutOfReach(ways)) =
            if let Some(at) = to_list.pop() {
            if let Some(by) = e.solved_at {
            if let Some(i) = i.checked_sub(2 * n) {
            if let Some(later) = later {
            if let Some(m) = open {
            if let Some(made) = e.made_at.as_deref() {
            if let Some(MadeFor::AHypothesis(field, can_be_named)) = one.made_for {
            if let Some(MadeFor::AMatchedArgument(argument)) = one.made_for {
            if let Some(MadeFor::AnAction(action)) = &one.made_for {
            if let Some(mut job) = self.to_show_computed(cx, st, Span::default(), &printed)
            if let Some(name) = function {
            if let Some(part) = part.filter(|_| !unwritable(l as usize))
            if let Some(read) = known.as_ref().and_then(|it| read_before.get(it)) {
            if let Some(row) = self.seen.row_of_kernel(&[KernelRef::Sealed(d)])
            if let Some(side) = &mut job.side {
            if let Some(side) = (job.side.as_mut()).filter(|side| holds(&print) && counts(side)) {
            if let Some(t) = written_let[lvl as usize] {
            if let Some(text) =
            if let Some(through) = read_back_to_show(&cx.k, st, *v, kept) {
            if let Some(told) = names.records.get_mut(l as usize)
            if let Some(ty) = line.ty.map(through_lets).filter(|ty| tells(*ty)) {
            if let Some(within) = wanted(st, head) {
            if let Tm::CofSym(d) = ts.get(face) {
            if let Tm::Def(d, _) = node
            if let Tm::Def(d, _) = node {
            if let unify::Problem::Value { ty, lhs, rhs } = &c.problem
            if line.ty.is_none() {
            if line.ty.is_some() || line.too_large.is_some() {
            if line.value.is_some() {
            if lines[h as usize].shown {
            if lines[lvl as usize].shown {
            if made && self.seen.the_group_binds_or_labels(name) {
            if matches!(ts.get(head), Tm::Def(d, _) if at.seen.numbered_by_antt(d)) {
            if may && self.signature_state.is_none() {
            if may || self.opens_with_its_line(cx, d).is_some() {
            if may_be_solved && (self.display.hypotheses_of.iter()).any(|of| of.0.0 == h) {
            if metas.first_undetermined_in(ts, body, true).is_some() {
            if metas.is_level_meta(p)
            if metas.level_solution(p).is_some() {
            if named.is_empty() {
            if names.len() as u32 == arity {
            if noted.is_none() {
            if one.made_for == Some(MadeFor::AHostsOwn) {
            if one.made_for == Some(MadeFor::ASection) {
            if one.made_for.is_none() && function.is_none() {
            if opened.is_empty() {
            if own.is_empty() {
            if reader.is_some() {
            if refusal.related.contains(&it) {
            if seen == looked_at {
            if self.look_ups.all_were_read.take() {
            if self.record_info || !matches!(met.resource, Steps | Toil | StoreBytes) {
            if self.seen.stands_by_its_signature(d).is_some()
            if self.side_jobs.len() < before + MOST
            if shared == row.level_names.len() {
            if shown.names().len() > binders.len() && shown.names().starts_with(&binders) {
            if shown_as_variables::some_argument_projects(ts, &[piece]) {
            if sizes.is_some_and(|sizes| self.metas.zonked_size(ts, sizes, t) > SHOWN_STEPS) {
            if spec.kinds[l as usize] != LevelKind::Term || found.contains_key(&l) {
            if spec.names.too_large.contains(&l) {
            if st.steps_left() <= 4 * SHOWN_STEPS {
            if steps == LINE_GRANTS[0] {
            if t == before {
            if text.is_empty() { "…".into() } else { text }
            if this.written.names(Lvl(lvl)) {
            if told.insert(name.clone()) {
            if told.iter().any(|(earlier, _)| earlier.span == c.site) {
            if whole < MOST_TOO_LARGE && el.lines_too_large.get() < MOST_TOO_LARGE_IN_ALL {
            if writable
            if zonked != goal
            if_mentioned: bool,
            if_mentioned: false,
            in_a_body: self.signature_state.is_some(),
            in_a_body: self.signature_state.is_some(),
            in_a_signature: false,
            in_a_trial: false,
            InARecord::Face(ty) => Some(ty?),
            InARecord::Type => None,
            InARecord::ValueOf(name) => Some(at.cx.lookup(st, depth - 1 - name)?.ty),
            info: Vec::new(),
            instance: !label.instance,
            instance: None,
            instances_aside: guest.instances_aside,
            introduced_at: self.metas.entry(m).origin.site(),
            is: (tree, guest.from),
            is: String::new(),
            is_a_function: &|level| (el.amb.opaque_fns.iter()).any(|f| f.1 == level),
            is_a_function: &|level| here.contains(&level),
            is_around_the_part: None,
            it.0.lists_as(el.seen) && std::sync::Arc::ptr_eq(&it.1.words, &here.words)
            its.get_or_init(made).as_ref()
            job.reprint = self.record_anew(
            job.spec = Err(String::new());
            job.spec = Err(String::new());
            jobs.clear();
            jobs.extend(self.jobs_for_the_words_of(e));
            jobs.push(self.job_for_a_part(cx, st, (part, at), whose));
            jump: Lin::jump_of_a_step_after(self.lin.as_ref()),
            k,
            k,
            k,
            k: self.k.bind(st, name, ty),
            k: self.k.bind(st, name, ty),
            k: self.k.bind(st, shown, ty),
            k: self.k.clone(),
            k: self.k.define(st, name, ty, v),
            k: self.k.define(st, name, ty, v),
            keep = at;
            kept.extend_from_slice(&self.goals[held..]);
            kept.retain(|(it, _)| it.strong_count() > usize::from(there(it.as_ptr())));
            kept.truncate(from);
            KernelRef::Con(c) => Referent::Con(c),
            KernelRef::Def(d) => Some(self.def_read(d)?.ty),
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => Referent::Def(d),
            KernelRef::Record(r) => Referent::Record(r),
            KernelRef::Sealed(c) => Some(self.seal(c).0),
            KernelRef::Sort(s) => Referent::Sort(s),
            kind,
            kind,
            kind,
            kind: EntryKind,
            kind: EntryKind::Term,
            kind: InfoKind::NormalForm,
            kind: match cx.k.lookup(st, n - 1 - lvl).map(|b| st.m.view(b.ty)) {
            kinds,
            kinds: record.names.kinds.clone(),
            known &= levels[l as usize] < depth;
            last_prints: Default::default(),
            laws: (!native.is_empty())
            leave_fields_open: Set::default(),
            legible_as(this, st, t, InARecord::Type)
            len: parent.map_or(0, |p| p.len) + 1,
            let ((s, noted, open), cut, shared) =
            let ((t, unwritable, beside, written_there), (arity, leading), at) =
            let ((text, noted, _), cut, _) = shown;
            let (a, b) = (show(ls[0]), show(ls[1]));
            let (all, places) = &mut *cx.postponed.hovers_to_compute.borrow_mut();
            let (at, mut left_out) = (records.len(), 0);
            let (by, fit) = (
            let (depth, place) = (cx.k.lvl().0, cx.place_in_a_leaf());
            let (guest, its) = guests.get(&within.get()?)?;
            let (hidden, written) = beside;
            let (home, members) = symbol_members(&symbol)?;
            let (id, own) = self.fields_of(st, el, (x, b.ty), (stated_by.is_some(), false));
            let (instances, found) = el.left_out_of_prints(cx, st);
            let (is, cap) = (InARecord::Type, crate::report::PRINT_CAP);
            let (is, cap) = (InARecord::Type, crate::report::PRINT_CAP);
            let (leading, levels) = e.but_for(&gone);
            let (lets, mut one) = (
            let (level, place) = self.level_shown(&lines, *p);
            let (levels, its) = (0..all.len() as u32, parts.borrow());
            let (made, ts) = (root.made_at.as_deref()?, self.seen.terms());
            let (mut at, mut last) = (head, (None, 0));
            let (mut binders, mut body) = (Vec::with_capacity(made.at.len()), t);
            let (mut binders, mut ty) = (Vec::new(), metas.zonk_to_show(ts, st, e.ty_tm()));
            let (mut head, mut names) = (call, false);
            let (mut link, mut passed, mut to_come) = ((x, id, own), Vec::new(), Vec::new());
            let (mut live, lets) = (self.live_names.take()).expect("as above");
            let (mut named, shared) = (Vec::new(), over.min(at.cx.lvl().0));
            let (mut names, mut records) = (Vec::<Name>::new(), Vec::new());
            let (mut pairs, mut types) = (WrittenNow::over(depth), Vec::new());
            let (mut todo, mut met) = (vec![level], Set::<u32>::default());
            let (mut ty, mut left_out) = (a_part(st, ty), 0);
            let (mut variables, mut rest) = (Vec::with_capacity(made.at.len()), root.ty_tm());
            let (name, note, reachable) = if line.anon {
            let (name, parts) = self.parts_wanted(st, of)?;
            let (numbered, named) = (&unify::ByNumber, &crate::fillings::tree::unrenamed);
            let (of, in_hand) = (
            let (place, first) = (self.place(), antt_text::show::first_name);
            let (said, place) = match r.state {
            let (said, related) = self.not_in_scope(&shown).into_reason();
            let (shown_as, at) = (
            let (shown_as_data, found): (Reason, Found<'_>) = if let Some(about) = &c.about
            let (Some(made), ts) = (e.made_at.as_deref(), self.seen.terms()) else {
            let (spec, over) = match open[goal] {
            let (stand_for, level_places): (Vec<LevelShown>, Vec<error::Related>) =
            let (symbol, own) = (
            let (t, gone) = without_the_unfoldings(ts, stack, t, e.arity);
            let (t, out_of_scope, beside, mut written) = at_its_place(e, t);
            let (the_solvers, mut places) = why.into_reason();
            let (ts, depth) = (at.ts, at.cx.lvl().0);
            let (ts, depth) = (at.ts, at.cx.lvl().0);
            let (ts, depth) = (self.terms(), cx.k.lvl().0);
            let (ts, mut now) = (at.ts, WrittenNow::over(at.cx.lvl().0));
            let (ts, stack) = (self.seen.terms(), self.seen.stack());
            let (unchanged, recorded) = (as_recorded(), record.clone());
            let (zonked, anew) = match filled {
            let [one, other] = both.map(|ty| tree(read.put(by, around, ty)));
            let [what, is, quoted] = [what, is, quoted].map(str::to_string);
            let [whole, sixteenth] = too_large.get();
            let [whole, sixteenth] = too_large.get();
            let a_proof = |at: &u32| *at == meta::MadeAt::A_PROOF;
            let added = crate::matter::Added::TheCallCouldNotComputeWith {
            let added = crate::matter::Added::what_a_signature_may_wait_on(named);
            let added = crate::matter::Added::WhatTheTextCannotName { said };
            let added = crate::matter::Added::WhatTheTextCannotName { said };
            let again = open || to_read.is_some();
            let alike = |it: &&Printed| it.a_part.is_none() && it.quoted == one.quoted;
            let all = (0..ast.len() as u32).filter_map(|k| match ast.get(TmRef(k)) {
            let all = c.cannot_be_written(st, self.seen.terms(), &defined);
            let all = self.writable_in(terms);
            let anew = faces.iter().find(|anew| anew.at == face.at);
            let anew = filled != t && self.reads_bare(filled);
            let anew = job.reprint.get_or_insert(unchanged);
            let anew = place.as_ref().filter(|_| e.open).and_then(|k| {
            let answer = of_levels.contains(name)
            let apart = Cx {
            let as_it_is = (t, Vec::new(), Vec::new(), Vec::new());
            let as_kept: (Vec<TmId>, u32) = (kept.iter().map(|t| **t).collect(), *depth);
            let as_recorded = || Reprint {
            let asked = |(_, definition)| error::Related::Abstract { definition };
            let asked = |job: &NfJob| job.side.as_ref().is_some_and(is_it);
            let at = (e.place.as_ref(), &*again.scope());
            let at = (el.hover_place(), el.metas.level_names(&el.level_names));
            let at = (place.as_ref(), &names.0.scope);
            let at = self.name_at(tok).span;
            let at = |l: u32| all.get(l as usize).copied().flatten();
            let At { span, about } = at;
            let at_sight = (place.as_ref().filter(|_| ty != e.ty))
            let at_sight = at_sight.as_ref().unwrap_or(&e.at_sight);
            let at_sight = types_at_sight(&cx.k, st, &[t], depth);
            let b = self.k.lookup(st, n - 1 - lvl).expect("in range");
            let b = self.k.lookup(st, n - 1 - lvl).expect("in range");
            let b = self.scope.facts(lvl);
            let b = Self::facts(cx, st, el, lvl, surface, None);
            let bare = matches!(end, Tm::Var(_) | Tm::Type(_));
            let before = self.checkpoint();
            let before = t;
            let begins = (line.begins).map(|_| printed.next().expect("a text per beginning"));
            let begun = || cx.show_term_with_texts(st, self, (ready, of), texts, cap);
            let behind =
            let below = |(t, over): (TmId, u32)| {
            let beneath_as_data = |binders: &[(String, bool)]| {
            let beside = (all.iter().filter(|name| !in_the_telescope.contains(*name)))
            let between = yes + (no - yes) / 2;
            let binders = (e.arity - gone.len() as u32, leading);
            let binders = of.map_or(Vec::new(), |id| el.binders_of_a_field(id, k));
            let both = [
            let both = [*one, *other];
            let bound = (goal.or(record.goal)).and_then(|plain| {
            let bound = bound.into_iter().collect();
            let by_a_line = match row.kernel {
            let by_level = (named().zip(&variables))
            let c = printed.next().expect("a face's cofibration");
            let c = self.metas.constraint(id).clone();
            let c = self.metas.constraint(id);
            let cannot_tell = "antt cannot tell whether it has the type expected here";
            let cap = self.hover_cap().0;
            let cap = Some(crate::report::TERM_CAP);
            let case = it.run.map(|run| (run.copy, run.branch));
            let closed = (binders.iter().rev()).fold(body, |t, &(x, a)| ts.add(Tm::Pi(x, a, t)));
            let copier = pens.copier.asking(reader);
            let dear = st.steps() - began > 4 * granted;
            let defined =
            let defined = spec.lets.iter().chain(&spec.opened);
            let depth = place.context.lvl().0;
            let depth = self.scope.depth() - self.filled;
            let dimension = (asker.bound.get(k).map(|b| b.1))
            let e = &early[n];
            let e = k.value(st, n - 1 - l);
            let e = metas.entry(m);
            let e = self.metas.entry(*m);
            let earlier = self.k.lazy(st, el.terms().add(Tm::Proj(t, field)));
            let edit = self.decided_by(m, mentioned).into();
            let elaborated = elaborated.get_or_init(|| self.as_elaborated());
            let entries: Vec<(WrittenFor, u32)> = ([newest(true), newest(false)].concat())
            let f = Face {
            let faces_bear = el.faces_bear_on_instances(cx, &instances);
            let filled = (lets.iter_mut().chain(&mut spec.opened)).try_for_each(|(t, _lvl)| {
            let filled = match job.fields.is_empty() && job.lines.is_empty() && !job.paths {
            let filled = self.metas.zonk_to_show(ts, st, t);
            let filled_in = |it: &mut TermNoted| std::mem::replace(&mut it.filled_in, true);
            let finding = Finding::TermForTheKernelMentionsSomethingOpen {
            let first = antt_text::show::first_name(&o.name);
            let first = antt_text::show::first_name(&text);
            let first = antt_text::show::first_name(text);
            let first = if covered_by(e).is_some() {
            let forms = Box::new(c.forms(el)).into();
            let forms = unfold::HeldByLets::among(self, &made.reach, &|| writable.clone(), &branch);
            let free =
            let free = || self.stands_by_its_signature || !self.seen.name_taken(whole);
            let full = full_terms(&lines).into_iter().map(|t| (t, n));
            let full = terms.map(|t| {
            let function = match one.made_for {
            let g = printed.next().expect("a face's value");
            let gives_way = |k: usize, name| made.reach.gives_way(Lvl(made.at[k]), name);
            let goal = bound.as_ref().map(|bound| bound.term).or(goal);
            let goal = spec.goal;
            let had = definition_in(st, self.noted_in.env(), noted, level);
            let has_the_type = |st: &mut Reader<'_, '_>, whole: TmId| {
            let head = crate::elab::termmap::shifted(
            let head = match known {
            let head = st.through_solutions(part).v;
            let head = ty.stuck().then(|| st.spine(ty).head);
            let heads: Option<Set<u32>> = (entries.iter())
            let held = kept.len().min(self.goals.len());
            let here = WrittenHere {
            let here = || definition_in(st, at.env?, at.cx.lvl().0, level);
            let hidden = |name: &str| {
            let hint = el.terms().name_str(*name);
            let holes = self.goals.iter().filter(|_| self.record_info);
            let hypotheses: Vec<Rc<HypothesesAbove>> =
            let i = &mut self.info[e.info];
            let i = n - 1 - lvl;
            let implicit = (scope.telescope_of(lvl).iter().flat_map(|all| all.iter()))
            let implicit = binders.into_iter().skip(left_out).flatten();
            let in_the_telescope: Set<Name> = (variables.iter())
            let index = antt_terms::syntax::Ix(n.checked_sub(1 + level)?);
            let index = nth.map_or(i + more, |nth| more - 1 - nth as u32);
            let innermost = at.written.hypotheses.borrow().clone();
            let is_it = |it: &NfSide| it.quoted == one.quoted && (it.whole || it.is != "searched");
            let is_long = |it: &NfSide| it.quoted.len() > crate::report::BY_SHAPE.width;
            let it = (&**it.name, it.ty);
            let it = error::Related::Abstract {
            let it = k.value(st, depth - 1 - l);
            let it = seen.def_read(c)?;
            let its_fields_follow = parents.contains(&k)
            let its_own = || st.var_lvl(e).and_then(|_| st.m.part(st.peek(e), 0).some());
            let its_type = antt_terms::syntax::SortRef { data: c.data, sort };
            let k = 2 * n - 1 - i;
            let k = l as usize - depth;
            let known = antt_text::copy::ByLevel {
            let known = antt_text::copy::ByLevel {
            let known = there.map(|it| (it.key(), shown.0.0.clone()));
            let last = self.last_prints.borrow();
            let later = match (quoted, &c.about, &c.problem) {
            let lets = (Some(&lets), self.k.lvl().0);
            let lets = self
            let level = cx.lvl().0 - 1 - index.0;
            let levels = el.metas.level_names(&el.level_names);
            let levels = passed.chain(std::iter::repeat_n("_".to_string(), own));
            let levels = self.metas.level_names(&self.level_names);
            let line = &lines[l as usize];
            let line = &lines[lvl as usize];
            let lost = scope.lost_its_name(l) || own.written && nearer.is_some_and(|it| *it > l);
            let lost = self.through_lost.get().saturating_add(1);
            let lvl = self.scope.depth() as u32;
            let lvl = self.waiting[k];
            let m = match goes {
            let m = self.checkpoint();
            let made = || {
            let mark = st.m.var((depth + k) as usize, pairs[(k % n) as usize].1);
            let mark = variable(depth + k, marks.depth);
            let may = row.unfoldable || at_home(whole, row.name, seen.prefix());
            let may_be_named = |whole: &str| {
            let more = more.into_iter().map(|name| el.terms().name_str(name));
            let more = names.not_in_scope_in(part, &|l| cx.made_for(self, l), &|l| {
            let moved = ts.rebuild_free_vars(ty, &mut |ts, _, i, under| {
            let mut a_definition = false;
            let mut all: Vec<Name> = writable.iter().flatten().map(|w| w.0).collect();
            let mut any = false;
            let mut b = this.k.lookup(st, i).expect("in range");
            let mut beneath: Vec<(String, bool)> = Vec::new();
            let mut body = metas.zonk_to_show(ts, st, ts.add(Tm::Meta(m)));
            let mut body = t;
            let mut e = e;
            let mut end = ts.get(seen.def_read(def)?.ty);
            let mut goal = job.reprint.as_ref().and_then(|re| re.goal);
            let mut head = self.seen.def_body_alone_read(d)?.term()?;
            let mut in_front: Option<(Compared, [(SideIs, Part); 2])> = None;
            let mut job = (self.to_show_computed(cx, st, at, one)).unwrap_or_else(|| NfJob {
            let mut kept = kept.borrow_mut();
            let mut lambdas = Vec::new();
            let mut last = last_place.borrow_mut();
            let mut lets = std::mem::take(&mut spec.lets);
            let mut line = std::mem::replace(&mut lines[h as usize], blank());
            let mut named = Vec::new();
            let mut names = ContextNames::of(scope, depth as usize);
            let mut nodes: Map<u32, u64> = Map::default();
            let mut now = WrittenNow::over(depth);
            let mut one = WrittenNow::over(name);
            let mut pair_metas = ShownMetas::default();
            let mut part = &self.metas.entry(of).origin;
            let mut piece = self.read_back_for_a_hover(k, st, *piece, lets)?;
            let mut places = Vec::from_iter(refusal.iter().flat_map(|e| e.places()));
            let mut proofs = proofs.iter().copied();
            let mut quoted = None;
            let mut read = |st: &mut Reader<'_, '_>| {
            let mut rounds = 0;
            let mut show = |l: &antt_terms::level::Level| {
            let mut shown = self.hover_text(again.scope(), (e.depth, ty), (at_sight, None));
            let mut shown = ShownMetas::default();
            let mut shown_terms: Vec<TmId> = Vec::new();
            let mut sites = waiting.get(&g.span).cloned().unwrap_or_default();
            let mut stays = (0..).map(|k| !gone.contains(&k));
            let mut terms = Vec::new();
            let mut texts = (self.seen).texts_before_a_constructor(&decl.sorts[sort as usize].name);
            let mut unwritable: Vec<u32> = Vec::new();
            let mut value = self.value;
            let mut words = text[at + brace.len()..].split_whitespace();
            let mut writable = binders.len() as u32 == e.arity;
            let name = crate::names::shown(&names.names[l as usize]);
            let name = crate::names::shown(&one.name).into_owned();
            let name = match self.written_at(at) {
            let name = name_of(m);
            let name = names.get(defined as usize).copied().flatten()?;
            let name = self.metas.level_meta_legend(*p).name;
            let name = st.m.var(level as usize, ty);
            let name = |p: antt_terms::level::LevelParam| match self.level_names.get(p.0 as usize) {
            let named = (binders.iter().rev()).fold(body, |rest, (name, domain, _)| {
            let named = (id.map(|id| el.where_a_record_is_declared(id)))
            let named = |l| !all[l as usize] && its.iter().any(|it| it.0 == l);
            let named = |t: TmId| {
            let named = |w: &Option<Name>| w.is_some_and(|w| *terms.name_str(w) == *first);
            let named = || made.at.iter().zip(names.iter().copied());
            let named: Vec<&str> = why.names().collect();
            let named: Vec<String> = why.names().map(str::to_owned).collect();
            let names = (self.live_names.as_ref()).expect("the caller has moved them here");
            let names = LiveNames::new(levels, self.seen, self.brought_here(), Some(Vec::new()));
            let names = names_in(noted, &reach);
            let names = self.metas.level_names(&self.level_names);
            let names = self.metas.level_names(&self.level_names);
            let names = self.metas.level_names(&self.level_names);
            let names = unify::named_as_the_text_does(ts, &variables, &all, &kept, &gives_way);
            let near = || self.can_write(cx, whole).filter(|_| !shared);
            let nearer = written_at.get(&terms.name(&own.hint));
            let newest = |standing: bool| {
            let next = rest.chars().next();
            let no_line = binders.is_some() && writable[lvl as usize].is_none() && {
            let no_reason = why.is_empty();
            let note = (remarks.into_iter().flatten()).reduce(|a, b| format!("{a}; {b}"));
            let note = crate::report::capital_as_a_constructor_note(name, ty.as_str());
            let nothing = "and nothing that needs its value reduces.";
            let noting = |stuck_on: &[DefId]| {
            let now = d.gives_way(l, name, here);
            let now = self
            let nth = (named.iter()).position(|level| *level == marks.depth - 1 - i);
            let numbered = |(k, ty): (usize, TmId)| (terms.name(&k.to_string()), ty);
            let o = &self.metas.entry(*m).origin;
            let o = &self.metas.entry(m).origin;
            let of = Lvl(level.0 - 1 - i);
            let of_an_argument =
            let of_values = match end {
            let Ok(spec) = &mut job.spec else { continue };
            let one_case = cases[&(e.span, self.info[e.info].about)].len() == 1;
            let open = (std::iter::once(spec.goal).chain(defined.map(|l| l.0)))
            let open = |ty| el.metas.holds_any_metavariable(terms, ty);
            let out_of_scope = (binders.iter().filter(|b| b.2[0]).map(|b| b.0)).collect();
            let over = antt_text::copy::NOTHING_KNOWN;
            let own = definition.name.rsplit('.').next();
            let own = name.rsplit('.').next().unwrap_or(name);
            let own = row.level_names.len() - passes.levels().len().max(shared);
            let own = scope.facts(l);
            let pair = pairs[(k % n) as usize].0;
            let pair_as_data = Box::new(crate::matter::clauses::PairThatWaited {
            let pair_decided = |st: &mut Reader<'_, '_>, pair_metas: &mut ShownMetas| {
            let parameter = (i.0 as usize).checked_sub(k).and_then(|p| given.get(p));
            let part = (self.written.part(of)).or_else(|| self.written.private_part(of));
            let part = Box::new(error::PartOfTheGoal {
            let passed = passed.flatten().map(|l| l.show_with(&name));
            let passed = passes.levels().iter().skip(shared);
            let pens = self.hover_pens(cap, it != t);
            let piece = termmap::shift_a_graph(ts, st, piece, arrows as u32);
            let place = e.made_at.as_deref()?.written.as_ref()?;
            let place = places.remove(&(n as u32));
            let places = [FromTheStart(k), FromTheEnd(all - 1 - k)];
            let postponed = Rc::default();
            let printed = Printed {
            let proofs = (named().filter(|(at, _)| a_proof(at)).map(|(_, name)| name)).collect();
            let put = if k < n { pair.written } else { pair.value };
            let reach = cx.reach();
            let read = naming(st, (None, ty), n, LINE_GRANTS[1]);
            let read = self.shown_together(cx, st, None, [expected, actual], decided, true);
            let reads = match o.through {
            let reads = one_case && whole && self.is_read_back(&shown.0.0);
            let remarks = [note, why, crate::report::implicit_arguments(&implicit)];
            let root = self.metas.root_of(e);
            let row = seen.row_of_kernel(&[KernelRef::Sealed(d)])?;
            let said = crate::matter::reason::Reason(said);
            let said = match !said.contains('.') && self.seen.names_a_part_at(&self.place(), &said)
            let said = match by_a_line.as_deref().or_else(near) {
            let said = self.of_an_abbreviation(self.named_as_stated(Some(cx), &name), &line);
            let said = self.said_by_the_kernel(e, &self.functions_placed());
            let same = &mut |st: &mut Reader<'_, '_>, a, b| termmap::alike_where_read(ts, st, a, b);
            let seen = self.seen;
            let shared =
            let shared = if near().is_some() { shared as usize } else { 0 };
            let shared = row.module.shared_with(&self.modules).map_or(0, |it| it.0);
            let shown = (texts.into_iter().zip(terms)).map(|(text, &t)| (text, named(t)));
            let shown = antt_text::show::variables_shown(antt_text::show::Syntax::Surface, &term);
            let shown = shown.collect();
            let shown = variables_shown(Syntax::Surface, term);
            let shown = |f: &OpaqueFn| terms.name_str(el.name_in_hand(f.0));
            let shown: Vec<String> = assumed
            let shown: Vec<String> = shown.iter().map(|s| as_written(s)).collect();
            let shown_as = || self.named_as_shown(&crate::names::shown(&one.name));
            let sides_as_data = match sides(self, st, &c, Some(&mut pair_metas)) {
            let small = |t: TmId| termmap::size_at_most(terms, t, BY_VALUE_NODES).is_some();
            let Some((_, Some((names, proofs, beside, _)))) = &*last else {
            let Some((definition, at)) =
            let Some((definition, may)) = self.sealed_as(d) else {
            let Some((field, ty)) = tele.next(st) else {
            let Some((of, place, part)) = todo.pop() else {
            let Some((part, is_around)) = one.a_part.as_deref().cloned() else {
            let Some(first) = self.info.get(e.info).filter(|i| i.span == e.span) else {
            let Some(here) = read_back_to_show(k, st, ty, &[]) else {
            let Some(n) = again.take(step, self.seen, &here) else {
            let Some(record) = job.record.take() else {
            let Some(ty) = line.ty.or(line.begins) else {
            let Some(ty) = moved_down(ts, here, n - l) else {
            let Some(ty) = ty else {
            let Some(ty) = ty else { continue };
            let Some(whole) = self.whole_name_of(row.kernel) else {
            let sort = decl.con(c).sort;
            let spec = match &deeper {
            let stands = line.ty.filter(|_| ty.is_none()).filter(applies);
            let stands = |noted_in: &KCxt| {
            let stated_by = self.names_a_record(st, el, b.ty);
            let steps = granted();
            let steps = self.steps.take();
            let stuck = unfold::HeldByLets::at(self, el).that_are_stuck();
            let stuck_on = self.stuck_on(cx, st, values[goal]);
            let surface = if scan {
            let symbol = |s| Some(seen.def_read(s)?.name.clone());
            let t = place.asking(of, st, in_hand.iter(), |at, st| {
            let t = self.as_a_hover_writes(st, at, (depth, t));
            let t = self.metas.zonk_to_show(self.terms(), st, t);
            let t = st.quote_cof(cx.k.q(), *phi);
            let t = tidy::tidy(el, &this.k, st, t);
            let telescope = telescope_in_hand(skeleton, told);
            let telescope = telescope_in_hand(skeleton, told);
            let tells = |ty| match scope.record(lvl) {
            let term = copied(scope, t);
            let term = copier.term_under(names, floor, hidden, written, t);
            let term = if whole { term.plain() } else { &term };
            let term = printer().term_over_a_telescope(scope, known, beside, context, leading, t);
            let text = crate::report::Shown::text(crate::message::antt_syntax::term(term));
            let text = crate::session::one_line(self.src, &[], &[], sp);
            let text = texts.find(free).map(Into::into);
            let text = way.text(name);
            let texts = pens.copy_keeping_the_names(scope, depth, terms, &mentioned);
            let there = e.to_read.as_ref().filter(|_| reads);
            let there = one.over_the_variables(ts, &made.at).pairs;
            let there = Some(el.at_a_hover(self)).filter(|it| it.is_in_one_case())?;
            let there = |print| (last.iter()).any(|it| std::sync::Arc::as_ptr(&it.0) == print);
            let through = *(known.borrow_mut().entry(d)).or_insert_with(|| {
            let tight = k == 0 || *touches || matches!(*w, "." | "," | ")") || out.ends_with('(');
            let Tm::CofSym(symbol) = self.terms().get(self.seal(c).1) else {
            let Tm::Var(i) = terms.get(ty) else { return ty };
            let to_read = open || cut.is_none() && self.is_read_back(&s);
            let to_read = to_read.then(|| self.at_a_hover(cx));
            let told = is.filter(|_| nothing).unwrap_or(here);
            let told = |v: &&NotInScope| {
            let told = |v: &unify::Variable, at: u32| {
            let told: Vec<NotInScope> = more.iter().filter(told).cloned().collect();
            let told_as = |st: &mut Reader<'_, '_>| {
            let touches = matches!(tok.kind, ProjName | ProjNum(_));
            let ty = at.cx.lookup(st, depth - 1 - level)?.ty;
            let ty = line.ty.or(line.begins).map(|ty| (ty, n));
            let ty = match lets.contains(&l) || spec.opened.iter().any(|it| it.1 == l) {
            let ty = match open(ty) {
            let ty = match steps == LINE_GRANTS[0] {
            let ty = printed.next().expect("a type per shown line");
            let ty = self.as_a_hover_writes(st, at, (e.depth, ty));
            let ty = self.metas.zonk_to_show(ts, st, anew.unwrap_or(e.ty));
            let ty = self.stated(None, &data.sorts[sort.sort as usize].name);
            let ty = Shown::text(match line.kind {
            let ty = st.head_in_a_share(ty);
            let ty = terms.field(fields, k).1;
            let ty = ty.or(line.ty).and_then(|t| below((t, depth)));
            let types = (job.spec.as_ref().ok().filter(|spec| spec.opened.is_empty()))
            let types = std::mem::take(&mut spec.types);
            let types: Vec<_> = types.into_iter().enumerate().map(numbered).collect();
            let uncounted = &mut termmap::Uncounted::in_a_task(self.seen.stack());
            let uncounted = &mut termmap::Uncounted::in_a_task(stack);
            let until = st.steps().saturating_add(LINE_GRANTS[1]);
            let until = st.steps().saturating_add(SHOWN_STEPS);
            let value = (ty, cx.identity().0);
            let value = line
            let value = line.value.filter(|_| moves);
            let value = st.force(self.k.value(st, n - 1 - defined)).v;
            let value = value.flatten();
            let value = value.or(line.value).map(below);
            let what = match r.text.as_str() {
            let what = NotYet::of(Outstanding::WhatIsToBeDetermined, what.into());
            let whole = for_a_note.get() && term.supposes_a_line();
            let whole = seen.def_read(d)?.name;
            let whole = shown.1.is_none() && !shown.0.2;
            let whose = (of.to_string(), place as u32, Span { start, end });
            let whose = |job: &NfJob| job.side.as_ref().map(|side| side.of_a_later_refusal);
            let whose = |shown: &ShownMetas, places: &mut Vec<error::Related>| {
            let why = (line.too_large)
            let why = antt_text::words::in_words(&met);
            let why = format!(
            let why = self.the_solvers_reason(&e);
            let wide: Vec<usize> = (self.goals.get(job.goal).into_iter())
            let wide_values =
            let writable = made.reach.writable_in(ts, made.depth);
            let written = binders.iter().map(|b| b.2[1]).collect();
            let written = writable[lvl].map(|w| terms.name_str(w));
            let written: Vec<bool> = (of_a_boundary.borrow().clone())
            let written_out = |t: TmId, nodes: &Map<u32, u64>| {
            let x = terms.add(Tm::Var(antt_terms::syntax::Ix(n - 1 - lvl)));
            let zonked = match zonked == goal {
            lets,
            lets.as_written.named_in(by, st, (t, cx.lvl().0), &fit)
            lets.one_by(&|name, _| shown.iter().any(|it| **it == *self.terms().name_str(name)))
            lets: it.by_node(),
            lets: lets_read,
            lets: Vec::new(),
            level_bounds: (ast.levels_at_least(level_names.len())).unwrap_or_default(),
            level_bounds: self.level_bounds.clone(),
            level_names,
            level_names,
            level_names,
            level_names: el.metas.level_names(&el.level_names),
            level_names: self.metas.level_names(&self.level_names),
            levels.iter().map(|l| l.and_then(at)).collect::<Vec<_>>()
            levels.map(|l| its.iter().any(|it| it.1.0 == l)).collect()
            levels: (metas.levels.iter().copied())
            levels: depth..depth + n,
            lin,
            lin: bound.step(LinEv::AppliedOnly(lvl, telescope_in_hand(skeleton, told))),
            lin: cx.step(LinEv::Guest(cx.reach(), cx.lvl().0)),
            lin: if newly.is_empty() && turned.is_empty() {
            lin: match self.display.written_by(id, name) {
            lin: None,
            lin: self.step(LinEv::Bind {
            lin: self.step(LinEv::Bind {
            lin: self.step(LinEv::Kernel { depth }),
            lin: self.step(LinEv::Kernel { depth }),
            lin: self.step(LinEv::ReadBy(lvl, telescope_in_hand(skeleton, &[]))),
            lin: self.step_defining(
            lin: self.step_defining(
            lin: self.step_defining(
            line.anon &= !line.named_if_mentioned;
            line.anon = false;
            line.if_mentioned = true;
            line.kind = match view_unless_defined(st, b.ty) {
            line.named_if_mentioned = line.anon && line.shown && *mentioned;
            line.shown = true;
            line.ty = Some(legible(this, st, ty));
            line.value
            line.value = match line.kind {
            LINE_GRANTS[match lost {
            line_of[l as usize].is_some() || (left_out(l) && record.names.written[l as usize])
            line_of[line.level as usize] = Some(at);
            line_types: (!their_types.is_empty()).then(|| (computed_lines, held(their_types))),
            lines,
            lines.push(Line {
            lines: (order.iter())
            lines: Vec::new(),
            lines: Vec::new(),
            lines[h as usize] = line;
            lines_too_large: Default::default(),
            LinEv::Alias { lvl, name } => {
            LinEv::AppliedOnly(lvl, telescope) | LinEv::ReadBy(lvl, telescope) => {
            LinEv::Bind { lvl, .. } => (lvl.0 + 1, before.1 && lvl.0 == before.0),
            LinEv::Bind { lvl, name, surface } => {
            LinEv::Guest(reach, depth) => {
            LinEv::Hide(levels) => {
            LinEv::Kernel { depth } => (depth, depth == 0 && before == (0, true)),
            LinEv::Kernel { depth } => {
            live_names: None,
            LiveNames::new(levels, el.seen, here.clone(), None)
            LiveStep::Assign(lvl, b) => scope.assign(lvl, &b),
            LiveStep::Begin(_) => {}
            LiveStep::Checkpoint => self.checkpoints.push(scope.checkpoint()),
            LiveStep::FoundAgain(found, faces_bear) => {
            LiveStep::Hold(name) => scope.hold(name),
            LiveStep::Printed(n) => return Some(n),
            LiveStep::Push(b) => scope.push(&b),
            LiveStep::Restore(n) => scope.restore(self.checkpoints[n]),
            LiveStep::Truncate(depth) => scope.truncate(depth),
            look_ups: Default::default(),
            loop {
            loop {
            loop {
            loop {
            lost && !self.display.matched.has(Lvl(l as u32))
            lvl.0 < self.k.lvl().0,
            Map<u32, (Name, [bool; 2])>,
            marks.depth,
            marks.note(
            match &c.problem {
            match &written {
            match (&node.ev, node.elaborated.definition) {
            match (asked.put_as_built(at, st, (over, t)), asked.read.get()) {
            match c {
            match el.terms().get(body) {
            match full {
            match head {
            match is_in_both(between) {
            match o.head.is_empty() {
            match one == other && full[0] != full[1] {
            match opened.len() < MOST_OPENED && st.steps() < spent_at {
            match part {
            match read {
            match shown {
            match terms.get(head) {
            match texts.iter().any(|(at, _)| *at == node) {
            match tok.kind {
            match ts.get(phi) {
            matches!(one.written, WrittenAs::Whole(.., TypeTold::ByThePlace))
            may_be_unfolded: shut.into_iter().map(|(_, one)| one).collect(),
            meta::Origin::ConType {
            meta::Origin::ConType { con, .. } => format!(
            meta::Origin::ConType { con, site, .. } if self.metas.as_a_function.contains(site) => {
            meta::Origin::ConType { site, .. }
            meta::Origin::Field {
            meta::Origin::Field { con, field, .. } => Data::Field {
            meta::Origin::Field { con, field, .. } => {
            meta::Origin::Field { item, .. } => (*item)?.node,
            meta::Origin::Field { item, .. } => self.item_to_write((*item)?),
            meta::Origin::Guarded { span, .. } if self.metas.has_a_hole_within(*span) => {
            meta::Origin::Guarded { text, .. } => Data::TermThatWaits {
            meta::Origin::Hole { .. } => Data::Hole,
            meta::Origin::Hole { span } => match self.place_of_the_token(*span) {
            meta::Origin::Implicit {
            meta::Origin::Implicit {
            meta::Origin::Implicit { applied, .. } => applied.item?.node,
            meta::Origin::Implicit { applied, .. } => self.item_to_write(applied.item?),
            meta::Origin::Implicit { applied, .. } if applied.opened.is_some() => {
            meta::Origin::Implicit { applied, .. } if applied.projection => applied.opened,
            meta::Origin::Implicit { applied, head, .. }
            meta::Origin::Implicit { head, binder, .. } => Data::Implicit {
            meta::Origin::Lifted { name, .. } => Data::WhereBound {
            meta::Origin::Placeholder { .. } => Data::Blank,
            meta::Origin::Placeholder { span } => match self.place_of_the_token(*span) {
            meta::Origin::Projected { field, what, .. } => Data::Component {
            meta::Origin::Pruned { what, .. }
            meta::Undetermined::Level(_) => self.what_decides(open),
            meta::Undetermined::Level(p) => self.undetermined_level_as_data(p).1,
            meta::Undetermined::Level(p) => {
            meta::Undetermined::Level(p) => {
            meta::Undetermined::Level(p) => {
            meta::Undetermined::Meta(m) => crate::matter::NotYet::of(
            meta::Undetermined::Meta(m) => FirstOpen::Metavariable {
            meta::Undetermined::Meta(m) => self.undetermined_as_data(m).decided_by,
            meta::Undetermined::Meta(m) => {
            meta::Undetermined::Meta(m) => {
            MetaName::shown_as(self.metas.level_meta_legend(p).name),
            metas,
            metas.it_fits(m, terms);
            metas: &el.metas,
            metas: meta::MetaCxt::new(decl_levels, seen.stack())
            metas: self.metas.numbers(),
            modules: ModulePrefix::default(),
            n,
            name: legend.name,
            name: legend.name.clone(),
            name: self.metas.shown(m),
            named = forms.put(self, (depth, named), is, cap);
            named,
            named,
            named: match by {
            named_bare: None,
            named_bare: self.named_bare.clone(),
            named_if_mentioned: bool,
            named_if_mentioned: false,
            named_to_unfold: Vec::new(),
            names
            names,
            names,
            names,
            names,
            names,
            names,
            names,
            names.helpers = el.helpers_for(self, terms);
            names.sort_by(|one, other| one.0.cmp(&other.0));
            names: (*by).clone(),
            names: found.names.as_deref().cloned().unwrap_or_default(),
            names: metas.names.clone(),
            names: names.clone(),
            names: names.clone(),
            names: names.map(|(id, name)| (*id, terms.name(name))).collect(),
            names: vec![NameIn { at: 0..0, of }],
            names: Vec::new(),
            names: Vec::new(),
            names_a_held_form: false,
            names_of_prints: Default::default(),
            narrowed_as_told: Vec::new(),
            native: native.into_iter().map(of_a_module).collect(),
            newest.determined.set(true);
            next = above.outer.take();
            next = leaf.outer.take();
            nf_jobs: Vec::new(),
            node => reference(st, node).unwrap_or(Tm::Prf),
            Node::App(f, args) => {
            Node::Data(d, sort, _) => Tm::DataTy(
            Node::Def(d, ls) => Tm::Def(st.def(d), levels(st.m.terms.levels(ls).len().min(1))),
            Node::Def(Item::Known(it), _) if antt_text::names::names_a_form(&it.name) => {
            Node::Ext(n, family, _) => {
            Node::Pi(a, b) => Tm::Pi(name(st.m.terms.binder(t)), part(a, 0), part(b, 1)),
            Node::Proj(of, label) => Tm::Proj(part(of, 0), name(label)),
            Node::Record(r, _) => Tm::RecordTy(RecordId(id(r.0)), levels(0)),
            Node::RecTy(labels, types) => {
            Node::Sub(a, ..) | Node::The(_, a) => return part(a, 0),
            Node::Var(i) => Tm::Var(antt_terms::syntax::Ix(i)),
            Node::Var(i) if i >= bound => {
            None => (PRINT_CAP, CutBy::Display),
            None => *lvl,
            None => by_a_let().and_then(|(name, d)| {
            None => crate::matter::clauses::Undetermined {
            None => format!(
            None => LevelKind::Prf,
            None => None,
            None => pens,
            None => pens,
            None => pens,
            None => self.named_bare(declared, None),
            None => self.said(name),
            None => Some(false),
            None => Some(None),
            None => t,
            None => the_first_nodes_of(self, t, SHOWN_STEPS as usize, true),
            None => todo.push(part),
            None => {}
            None if in_a_match => self.a_capital_binds_at(tok, sort),
            None,
            not_admitted: Default::default(),
            not_in_scope: metas.not_in_scope.clone(),
            noted_in: self.k.clone(),
            noted_in: self.k.clone(),
            NotedHere {
            notes: Vec::new(),
            NotYet::of(
            NotYet::of(Outstanding::WhatDecidesAMetavariable, edit)
            now
            now
            now.pairs.extend(&built.pairs);
            now[line.at] = (line.ty, line.value);
            o.clause.start <= hole.start && hole.end <= o.clause.end && o.value.1 <= n
            occurs(&name, by_number(&name))
            of,
            of: self.origin_as_data(root),
            of_a_boundary.replace(Some(levels.clone().map(named).collect()));
            of_a_goal: true,
            of_a_later_refusal: None,
            of_a_line: false,
            of_an_abbrev: false,
            of_an_unfoldable: false,
            of_holes_as_told: Default::default(),
            of_hovers: Vec::new(),
            OfAModule {
            Ok((t, _)) => Ok(t),
            Ok((t, _)) => Some(*t),
            Ok((t, mut found)) => {
            Ok((t, mut found)) => {
            Ok(crate::elab::termmap::shifted(ts, put, 0, bound))
            Ok(match part {
            Ok(t) => {
            Ok(ts.add(Tm::Var(Ix(index + bound))))
            on_natives: false,
            on_unfolding: native,
            one
            one == other
            one.note(ts, [value, ts.add(Tm::The(ty, value))], 0, false);
            one_by_one,
            only_long: true,
            open,
            open.fill(true);
            open: false,
            opened,
            opened.extend(stuck.take_from(el, &mut lets, n));
            opened: (opened, opened_left_out),
            opened: self.opened_here().clone(),
            opened: self.opened_here().clone(),
            opened: std::sync::Arc::new([]),
            opened_in_clauses: Vec::new(),
            operator,
            origin,
            other => format!("in place of {}", other.describe()),
            other => {
            out.push_str(w);
            outer,
            over: None,
            pairs.pairs.into_iter().zip(types).collect()
            parameter.copied().unwrap_or(ty)
            parent: self.lin.clone(),
            part
            Part::tell_apart(one, other, |one, other| one.print() == other.print());
            Part::Term(term) | Part::Clipped(term, _) => Some(term),
            part_of: None,
            part_of_the_goal: None,
            parts.note(ts, both, 0, false);
            parts.replace(c.parts(self.seen.terms(), &all));
            passed,
            passed_on_by: passed_on_by.map(module),
            past_the_bound,
            path.extend(self.applied[at..keep].iter().rev().map(|it| it.0.clone()));
            path.push(node);
            paths: false,
            paths: false,
            patterns: Default::default(),
            patterns_unwritten: None,
            Pens { copier, ..pens }.hover_text(scope, ts, (depth, it), at_sight)
            pens.copier = pens.copier.asking_of_instances(reader);
            place.where_names = place.where_names.iter().cloned().chain(more).collect();
            place.written.defined.borrow().0
            place: record.place,
            place: self.place(el),
            place: self.place(el),
            places.contains(&origin.site()) && sites.contains(&(origin.site(), origin.describe()))
            places.push(error::Related::Introduced {
            places_of_goals: Map::default(),
            postponed: Rc::default(),
            postponed: Rc::default(),
            postponed: self.postponed.clone(),
            postponed: self.postponed.clone(),
            postponed: self.postponed.clone(),
            postponed: self.postponed.clone(),
            postponed: self.postponed.clone(),
            postponed: self.postponed.clone(),
            postponed: self.postponed.clone(),
            postponed: self.postponed.clone(),
            printed.next().is_none(),
            printed: false,
            printed: Few::default(),
            printed_early: Vec::new(),
            printer().term_of_a_context_leaving_out(names, known, t)
            printer,
            prints_for_a_host: Default::default(),
            proper,
            q.replace(Some(what().into()));
            question: Some(sink.clone()),
            quoted,
            quoted: printed.quoted.clone(),
            quoted: shown.print().into_text(),
            quoted: stated.print().into_text(),
            quoted: String::new(),
            Rc<[meta::Writable]>,
            read(self, st, h, &mut line);
            read: self.bodies_read.clone(),
            read: self.read_in_the_run.clone(),
            read_again::ReadsAgain::new((el.seen, &shared), around, at)
            read_back(this, st, v, (below, false)).or_else(|| {
            read_back_to_show_naming(&self.k, st, (None, v), &[], lets, SHOWN_STEPS)
            read_back_to_show_naming(&self.k, st, v, &[], (lets.as_ref(), below), steps)
            read_in_the_run: Default::default(),
            reads && !here.where_names.iter().any(|w| **w == *first)
            reads_bare: &|t, _| self.reads_bare(t),
            reason = "a hover's text, made only for a group whose types are recorded, which leaves no record"
            reason = "as the printer above: for the same text"
            reason = "every caller calls Seen::printed on what it copies"
            reason = "every caller calls Seen::printed on what it prints"
            reason = "Seen::printed is called beside each copy"
            record: cx.record_of_the_variable(st, el, lvl),
            record: None,
            record: None,
            record_info: false,
            record_projections: false,
            record_variables: (!of_records.is_empty())
            records,
            records.push((lvl, named.unwrap_or_default(), left_out));
            records[*at].fields.push(crate::report::FieldLine {
            refusal.related.extend(related);
            refusal.related.push(related);
            refuse(why),
            refused,
            related,
            related.push(error::Related::Introduced {
            related.push(place);
            remedy,
            remedy,
            remembered(move |n: &str| display_name_taken(seen, n)),
            remembered(move |n: &str| kept_from_an_unwritable_binder(seen, &here, n)),
            reprint: None,
            reprint: None,
            reqs.push((full, *c));
            reqs.push((full, *g));
            reqs.push((full, ty));
            rest.starts_with(antt_text::print::CUT_MARKER)
            restart: false,
            return "…".into();
            return (
            return (said, Vec::new(), Vec::new(), holed);
            return (short, None, false);
            return (t, true);
            return (UnderivedWhy::Shape, "is a higher inductive type, or declared together with one, and nothing is derived for those — no `NoConfusion`, congruences or `Below`".into());
            return (UnderivedWhy::Shape, "was declared by a program that asked for no derived definitions (`no_confusion`, `Below` and their like)".into());
            return (whole, None, true);
            return as_built;
            return DecidingGuard {
            return Err((crate::message::words(SHOWN_FOR_A_PRETYPE), None));
            return Err(first.and_also(told.map(|(failure, _)| failure)));
            return Err(String::new());
            return error::Legend::default();
            return error::Legend::default();
            return error::Legend::default();
            return error::Legend::default();
            return format!("{}…", brief.trim_end());
            return jobs;
            return match head.and_then(|it| st.reference(it)) {
            return none.then(begun).map(|it| it.as_a_beginning().into());
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return Ok(None);
            return Ok(Vec::new());
            return on_one_line();
            return read;
            return read_back_a_graph_to_show(k, st, ty, &[], (None, lets), steps);
            return refuse(why);
            return refuse(why.then(self.holed_among_these(Some(cx), &printed, &stuck_on)));
            return said.naming(line.into_iter().map(asked).collect());
            return Said::ready(crate::names::shown(text).into_owned());
            return self.clone();
            return self.decided_by(of, true).into();
            return self.source_of(t);
            return self.whose(metas);
            return Some((sort, None, c));
            return Some(self.whole_name_said(whole));
            return Some(written);
            return String::new();
            return t;
            return t;
            return t;
            return ts.add(Tm::Prf);
            return vec![c];
            return Vec::new();
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            room.set_left(room.left().saturating_add(bytes));
            room.set_left(room.left().saturating_sub(bytes));
            root = &self.metas.entry(*from).origin;
            root = &self.metas.entry(*from).origin;
            run: None,
            run: Some(run),
            run: Some(self.run_in(cx, st)),
            run: Some(self.run_in(cx, st)),
            said = said.then(self.of_an_abbreviation(named, &line));
            said,
            said,
            said.as_slice().iter().map(Part::print).any(|text| {
            same_lets: 0,
            scope,
            scope.push(&crate::live_scope::LiveBinder {
            scope.show_at(
            scope.show_at(
            sealed_met: Vec::new(),
            seeks: false,
            seen += 1;
            seen,
            seen,
            seen.for_a_refusal_alone(|apart| {
            seen.limit_felt(error::Limit::of(met.resource));
            seen: el.seen,
            self.amb.opened_in_a_guest.clone_from(&e.opened);
            self.applied.clear();
            self.applied.push((node, m));
            self.apply(cx, st, el, (&node.ev, node.elaborated.definition));
            self.asking_for_hovers(st, (&place.written, place.env?), |st, asked| {
            self.at.clear();
            self.at.insert(Rc::as_ptr(&node), self.applied.len());
            self.beginnings.clone(),
            self.beginnings.replace(Some(bytes)),
            self.checkpoints.clear();
            self.describes(own)
            self.filled = 0;
            self.finish_goal_records(st);
            self.finish_nf_jobs(root, st, refusal);
            self.goals.push(Goal {
            self.goals_changed_from(0);
            self.goals_changed_from(0);
            self.held.clear();
            self.held.push((id, self.applied.len(), before));
            self.hold(cx, el);
            self.hover_dropped(first.ty.len());
            self.hover_printed(s.len());
            self.hover_printed(text.len());
            self.idle.now.push(note.clone());
            self.info.push(Info {
            self.info.push(Info {
            self.keep_for_its_head(cx, st, (&text, term), by);
            self.lets.clear();
            self.live_names = Some((live, lets));
            self.look_ups.reads_types_back.set(false);
            self.look_ups.reads_types_back.set(true);
            self.lvl().0 > 300 || {
            self.lvl().0,
            self.may_stand_in(at, st, &named)
            self.metas
            self.metas
            self.metas.came_through.set(None);
            self.metas.is_solved_outright(self.terms(), m)
            self.nf_jobs.clear();
            self.not_named(&named, metas)
            self.note_node_below(cx, st, self.name_at(tok), ty, InfoKind::Name, level);
            self.note_once(Note::new(at, NoteKind::VariableLikeAConstructor, note));
            self.push(b);
            self.restart = false;
            self.restore(m);
            self.restore(self.origin);
            self.same_lets = 0;
            self.scope = Some(LiveNames::scope_under(levels, seen, here.clone()));
            self.scope.hold(el.terms().name_str(name));
            self.scope.truncate(depth);
            self.sealed_met.push(c);
            self.seen = seen;
            self.seen.limit_felt(error::Limit::Steps);
            self.seen.printed(t);
            self.seen.printed(t);
            self.show_tm(cx, st, t).print().into_text()
            self.side_jobs.clear();
            self.side_jobs.push(job);
            self.side_jobs.push(NfJob {
            self.step(|| LiveStep::Hold(el.terms().name_str(name)));
            self.step(|| LiveStep::Truncate(depth));
            self.the_text_writes(variable, WrittenAs::InAMark(part, here), None);
            self.through_lost.set(if dear { u32::MAX } else { lost });
            self.waiting.push(self.scope.depth());
            self.waits_on_in_words(name.clone(), barred, native, what)
            self.where_names.iter().any(|n| **n == *text)
            self.written.names.borrow_mut().push(l);
            served = match ts.get(served) {
            shadows: Vec::new(),
            short
            shown = Some(match shown {
            shown,
            shown.names().len() >= depth && binders.starts_with(shown.names())
            shown.not_in_scope.extend(told.into());
            shown: all,
            shown: bool,
            shown: false,
            shown_as: crate::matter::MetaName::shown_as(legend.name),
            shown_as: crate::matter::MetaName::shown_as(self.metas.shown(m)),
            shown_as: metas.shown_as.clone(),
            side.as_data = Some((compared.clone(), is));
            side.differ = false;
            side.part_of_the_goal = Some(Box::new(error::Related::PartOfTheGoal(part)));
            side: None,
            side: Some(side),
            side_jobs: Vec::new(),
            signature_pis: Set::default(),
            signature_state: None,
            sites.dedup();
            sites.retain(|s| !(g.span.start <= s.start && s.end <= g.span.end));
            sites.sort();
            sizes.insert(t, size);
            so_far.set(None);
            solved_late: Vec::new(),
            solved_to: solved_to.map(crate::matter::ShownLevel::as_printed),
            Some(
            Some(&b) => crate::matter::clauses::Undetermined {
            Some((_, false)) => LevelKind::Term,
            Some((_, may)) => (may && self.signature_state.is_some()).then_some(true),
            Some((_, read)) => read,
            Some((_, true)) => LevelKind::Dim,
            Some((by_level, proofs, beside, writable.into()))
            Some((l, moved.ok()?))
            Some((name.into_owned(), dimension))
            Some((parts.into_iter().rev()).map(move |(place, part)| (name.clone(), place, part)))
            Some((v, None)) => {
            Some((v, Some(read)))
            Some((whole.clone(), may))
            Some(*depth)
            Some(_) => format!(
            Some(_) => t,
            Some(a_field(st, last, at.1))
            Some(antt_text::show::Spelling::Through(path)) => {
            Some(bytes) => pens.with_output_cap(bytes),
            Some(bytes) => pens.with_output_cap(bytes),
            Some(cap) => pens.with_output_cap(cap),
            Some(entries) => Lvl(entries.iter().find(|(l, _)| *l == lvl.0)?.1 as u32),
            Some(form) => self.of_a_form(Some(cx), None, form),
            Some(its) => size = size.saturating_add(*its),
            Some(l) => {
            Some(lets) => {
            Some(like) => self.warns_of_a_variable(None, tok, like, bound_in),
            Some(of_values && !seen.is_an_axiom(def) && seen.stands_by_its_signature(def).is_none())
            Some(room) => ([(DATA_CAP, CutBy::Type), (room.left(), CutBy::Answer)].into_iter())
            Some(size) if size <= SHOWN_STEPS => {
            Some(Spelling::Behind(_, from))
            Some(Spelling::OutOfReach(_)) => (as_a_term_states_it(), remedy),
            Some(Spelling::OutOfReach(_)) => (self.said(&name).to_string(), remedy),
            Some(Spelling::OutOfReach(_)) => Said(self.seen.out_of_reach_mark(name), true),
            Some(Spelling::OutOfReach(_)) if !barred => (
            Some(Spelling::OutOfReach(_)) if !barred => {
            Some(Spelling::Through(path)) => match self.seen.passed_on_by(&name) {
            Some(Spelling::Through(path)) => match self.seen.passed_on_by(&name) {
            Some(Spelling::Through(path)) => Said::ready(self.whole_name_said(&path)),
            Some(ts.add(Tm::Var(index)))
            Some(TypeHead::Definition(st.def(d), args.len()))
            Some(way) => Said::ready(crate::names::shown(&way.text(name)).into_owned()),
            Some(written) => self.item_spelled(None, written, false),
            some.set(some.get() || through);
            span,
            span,
            span,
            span,
            span,
            span: self.span(e),
            span: self.toks.span(tok),
            spans: Spans::default(),
            spec,
            spec.goal = zonked;
            spec.lets = lets;
            spec.names.variables = (n, variables.clone());
            spec.types = (types.into_iter())
            spec: cx.job_with_no_types(st, self, term, printed.names.clone(), always, &[]),
            spent: st.steps(),
            src,
            st,
            stack: el.seen.stack(),
            stack: seen.stack(),
            stand &= had.is_none() || (level < shared && here() == had);
            stand.extend(stands.map(|t| (Some(at), t)));
            stands,
            stands_by_its_signature: false,
            stands_for,
            stands_for: crate::matter::NotYet::of(
            steps,
            steps.extend([LiveStep::Begin(level_names.clone()), LiveStep::Checkpoint]);
            steps.find(|step| step.determined.get() || matches!(step.ev, LinEv::Kernel { .. }));
            steps.push(step());
            steps: st.steps(),
            stuck_on: None,
            supposes: false,
            supposes: false,
            supposes: true,
            surface,
            surface,
            surface,
            surface,
            surface: self.surface.clone(),
            surface: self.surface.clone(),
            surface: self.surface.clone(),
            surface: self.surface.clone(),
            surface: self.surface.clone(),
            surface: surface::Surface::default(),
            symbols: self.body_symbols.borrow().clone(),
            t = termmap::map_nodes_of_a_graph(ts, st, t, false, &mut |st, under, call| {
            tele = tele.advance(earlier);
            telescope: None,
            term,
            term,
            term,
            term: read.unwrap_or_else(|| self.terms().add(Tm::Prf)),
            term: t,
            termmap::map_nodes(ts, uncounted, t, 0, false, &mut |_, under, node| {
            termmap::map_vars_of_a_graph(ts, uncounted, t, &mut |_, under, i| {
            terms.add(Tm::Rec(terms.fields(&types)))
            terms.splice(first..first, writable.then(|| told_as(st)).flatten());
            terms: (metas.terms.iter().copied())
            terms: record,
            these,
            this.put_in_a_record(el, st, &written_now, true, (n, t), is)
            through
            through_lost: Default::default(),
            tidied: is_tidied.then_some(&tidied),
            tidied: None,
            Tm::Back(e) => (format!("{} ", crate::tactic::BACK_MARK), *e),
            Tm::DataTy(sort, _) => Some(sort),
            Tm::Head(head) => (head, ast.span(node), None),
            Tm::Head(Head::Con(one)) if one.len() == 1 => {
            Tm::Head(Head::Global(g, passes)) => {
            Tm::Meta(next) => (m, given) = (next, applied),
            Tm::OpApp { op, parts, args } => match (&parts[..], &args[..]) {
            Tm::RecordTy(id, _) => (self.record_read(id)?.fields, Some(id)),
            Tm::RecTy(fields) => (fields, None),
            Tm::SubTy(a, psi, u) => (a, psi, u),
            Tm::Var(_) | Tm::I0 | Tm::I1 | Tm::CofTop | Tm::CofBot | Tm::CofSym(_)
            to_read: None,
            todo.pop();
            todo.push((ty, l));
            toks,
            told.push((noting(&[]), later));
            told_beside: false,
            told_computed: false,
            told_computed: false,
            told_computed: false,
            told_computed: false,
            too_large: None,
            too_large: Option<(bool, u64)>,
            true => ", in brackets before the projection",
            true => at.text(self.src),
            true => crate::names::written_behind_package(module),
            true => crate::names::written_behind_package(name),
            true => error::Legend::default(),
            true => format!("({name})"),
            true => format!("({name})"),
            true => format!(": {}", Self::without_unfolding("it")),
            true => Remedy::ALemma,
            true => self.by_their_places(at, st, put, is).unwrap_or(put),
            true => self.guard_of(def).iter().all(holds),
            true => self.written.outer.clone(),
            true => Who::ItsBuilder,
            true => {
            true => {
            true => {}
            true if !named.contains(&level) => named.push(level),
            true if native => Remedy::Native {
            true if native => {
            ts.add(Tm::Var(antt_terms::syntax::Ix(over + under - 1 - level)))
            ts.for_each_reachable(&[*t], |_, form| {
            ts.get(node),
            ts.get(t)
            ts: el.terms(),
            ts: seen.terms(),
            ty
            ty: None,
            ty: Option<TmId>,
            ty: shown,
            ty: String::new(),
            ty: String::new(),
            ty: ty_tm,
            ty: TYPE_NOT_SHOWN.to_string(),
            type Found<'f> =
            types: Vec::new(),
            types_at_sight(&self.k, st, &[t], self.lvl().0),
            types_read_for_hovers: Default::default(),
            u32,
            U::LevelUnsolvable { lhs, rhs } => {
            U::Mismatch => None,
            U::Occurs { meta } => Some(Solvers::Occurs {
            U::OffItsBoundary { meta } => Some(Solvers::OffItsBoundary {
            U::Scope {
            U::Scope { meta, .. } | U::Occurs { meta } if stale(*meta) => None,
            U::SolutionPretype {
            U::SolutionUniverse {
            under_goals.retain(|(hole, blank)| {
            under_its_binders: &|item, binders| match ts.get(item) {
            unfold::HeldByLets::none(self.k.theory()).put(el, put, is, cap)
            unfold::unfolds_with_its_line(self.terms(), it, &holds, &symbol, &may_be_named)
            unfolding,
            unfolds
            unfolds: match barred {
            unfolds: None,
            unnameable: Default::default(),
            unnameable: unnameable[..].into(),
            unnamed_hyps: metas.unnamed_hyps.clone(),
            untried: false,
            untried: true,
            unwritable
            unwritable.dedup();
            unwritable.retain(|&l| st.var_lvl(self.k.value(st, n - 1 - l)) == Some(Lvl(l)));
            unwritable.sort_unstable();
            unwritten |= written.get(l as usize) != Some(&true);
            use antt_text::copy::TypeHead;
            use crate::matter::boundary_mismatch::Finding as OfABoundary;
            use crate::matter::clauses::SidesThatWaited;
            use crate::matter::reason::Reason;
            use crate::matter::{Compared, SideIs};
            value,
            value: None,
            value: Option<(TmId, u32)>,
            variable(if fits { level } else { level + n }, around)
            variables: (n, variables.1[..].into()),
            variables: Default::default(),
            vec![error::Related::Abstract { definition: name }],
            Vec::from_iter(all)
            Vec::new()
            Vec<crate::matter::NamedItem>,
            Vec<Name>,
            Vec<std::sync::Arc<str>>,
            View::IType | View::CofType | View::PrfType(_) => {
            waiting.push(crate::report::Waits {
            waiting: Vec::new(),
            waiting: Vec::new(),
            waits: (cx.k.lookup(st, n - 1 - lvl))
            waits_for,
            waits_for: (waits_for.iter())
            were_in_hand: Vec::new(),
            what
            what,
            what.into(),
            what: String::new(),
            where_arenas: Vec::new(),
            where_fns: lift::WhereFns::default(),
            where_names: self.where_names.clone(),
            where_names: self.where_names.clone(),
            where_names: std::sync::Arc::new([]),
            while (binders.len() as u32) < e.arity
            while (names.len() as u32) < arity {
            while let (Some(Some(next)), Tm::Pi(_, domain, rest)) =
            while let meta::Origin::Projected { from, .. }
            while let meta::Origin::Pruned { from, .. }
            while let Some((_, mark)) = marks.next_if(|m| m.0 == tok.span.end && m.1 != "(") {
            while let Some(l) = todo.pop() {
            while let Tm::App(f, _) = end {
            while let Tm::App(f, _) = ts.get(t) {
            while let Tm::App(it, _) | Tm::Proj(it, _) = ts.get(head) {
            while let Tm::SubTy(t, ..) | Tm::Pi(_, _, t) = end {
            while let Tm::Var(x) = terms.get(ty)
            Who {
            whole: self.place_of_text(lines, at),
            whole: true,
            whole_types: None,
            wholes,
            wide,
            wide_values,
            within(cap, t)
            within.set((self.metas.root_of(e).made_at.as_ref()).and_then(|it| it.reach.guest()));
            within.set(c.guest());
            woken_failures: Vec::new(),
            words,
            words.extend(
            words.nth(1) == Some("=") && !text[..at].ends_with("record ")
            words.push((tok.span.text(self.src), touches));
            words: Default::default(),
            worked_for: Vec::new(),
            writable.iter().map(Option::is_some).collect::<Vec<_>>()
            written,
            written.forms_at_the_end(self),
            written.put_in_a_record(at, st, (over, t), is)
            written.retain(|_| stays.next() == Some(true));
            written: &self.written,
            written: &self.written,
            written: &written,
            written: Default::default(),
            written: Rc::default(),
            written: Rc::new(WrittenAtALeaf {
            written: self.written.clone(),
            written: self.written.clone(),
            written: self.written.clone(),
            written: self.written.clone(),
            written: self.written.clone(),
            written: self.written.clone(),
            written: self.written.clone(),
            written: self.written.clone(),
            written: self.written.clone(),
            written: written.is_some(),
            Written::Term(e)
            Written::TermsAnd(ts, _) => ts[0],
            Written::TubeInAFace(_, cofibration) => cofibration,
            WrittenAt {
            yes = no;
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            {
            | crate::scope::OpenedFrom::Used(..)
            | crate::scope::OpenedFrom::UsedBehind(_) => None,
            | meta::Origin::ConType { what, .. } => Data::InWords {
            | meta::Origin::Projected { from, .. } = part
            | meta::Origin::Pruned { from, .. }
            | meta::Origin::Refined { from, .. }
            | meta::Origin::Refined { from, .. } = metas.entry(m).origin
            | meta::Origin::Refined { what, .. }
            | Written::AtAPartialType(e)
            | Written::InAV(e)
            | Written::Section(e)
            | Written::TubeInAFace(e, _) => e,
            |(t, _): &(TmId, _)| self.metas.undetermined_in(self.terms(), *t, true).is_some();
            |at: &At| within.is_none_or(|it| it.start <= at.span.start && at.span.end <= it.end);
            |job: &NfJob| (job.side.as_ref()).is_some_and(|it| it.of_a_later_refusal.is_none());
            |l: char, r: char| (brief.matches(l).count()).saturating_sub(brief.matches(r).count());
            |names, floor, beside, t| {
            |node: &&antt_text::show::Node| matches!(node, antt_text::show::Node::Written(_));
            |scope: Scope<'_>, t: TmId| crate::message::antt_syntax::term(copied(scope, t).plain());
            |side: &NfSide| sides.is_empty() || !(side.told_beside || sides.contains(&side.quoted));
            |st: &mut Reader<'_, '_>, c: &unify::Constraint, v: Val, shown: &mut ShownMetas| {
            |this: &Self, st: &mut Reader<'_, '_>, v: Val, (below, a_graph): (u32, bool)| {
            |tok: &&crate::token::Token| !tok.kind.is_virtual() && tok.span.end > tok.span.start;
            |t| (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t),
            |what: &str| NotYet::of(Outstanding::WhatAMetavariableStandsFor, what.into());
            || !(cx.written_lets_named_by(self.terms(), term, depth, &[])).is_empty()
            || matches!(open, meta::Undetermined::Level(p) if self.metas.level_origin(p).of_the_hole.is_some())
            || matches!(open, meta::Undetermined::Meta(m) if self.metas.is_hole(m))
            || self.copier(),
            || self.holds_something_open(term)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => format!(
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } else if c.kind == ElabErrorKind::BoundaryMismatch {
            } else if let (Some(k), Some(there), Some(left)) =
            } else if let Some((t, d)) = terms.pop() {
            } else if let Some(w) = &written
            } else if let Some(w) = written {
            } else if sixteenth < MOST_AT_A_SIXTEENTH {
            } else if steps == LINE_GRANTS[1] {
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
            }) as _
            }))
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            });
            })?,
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
            }],
         -> (CK, String, String, Option<[Part; 2]>) {
        !a_pun
        !tidy::mentions_toolkit(self, t)
        #[cfg(test)]
        #[expect(
        #[expect(
        #[expect(
        #[expect(
        #[expect(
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
        &mut self.scope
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
        &self,
        &self,
        &self.shared
        'a: 'n,
        'a: 'n,
        (
        (!binders.any(|b| self.fits(label, b))).then_some(found)
        (!said.is_a_mark() && !bare_is_hidden).then(|| in_brackets(said.to_string()))
        (0..self.k.lvl().0)
        (after.and_then(|it| it.strip_prefix('.')))
        (arguments, so_named): ArgumentsAtALeaf,
        (around, stand)
        (as_built, !holds_one(as_built))
        (at.unwrap_or(fallback), said, beside, bound, whose)
        (at.written.nearest(MOST_PAIRS_LOOKED_AT).any(lists)).then_some(name)
        (at_sight, reader): (&TypesAtSight, Option<&dyn antt_text::copy::Reader>),
        (c, whole): (antt_terms::syntax::ConRef, &str),
        (call, shared): (TmId, u32),
        (cx, at): (&Cx, &Theory),
        (cx.postponed.goals.borrow_mut()).insert((at.start, at.end), (apart, *expected));
        (cx.show_term(st, self, t), found)
        (declared, fields)
        (depth, t): (u32, TmId),
        (depth, t): (u32, TmId),
        (e, defined): (&meta::MetaEntry, &[(u32, TmId)]),
        (el, seen): (&'e Elab<'a>, seen::Seen<'a>),
        (el, seen): (&'e Elab<'a>, seen::Seen<'a>),
        (ev, definition): (&LinEv, Option<TmId>),
        (expected, actual, metas)
        (functions.iter())
        (goal, n): (TmId, u32),
        (head, given) = (f, given + args.len());
        (holed.into_iter().map(|(_, item)| item).collect(), refused)
        (job, names): AtTheEnd<'_>,
        (known && (unwritten || a_form || !defined.is_empty())).then_some(())?;
        (known, parts): (bool, bool),
        (lets, names, display, below): (
        (level + 1..n).rev().find_map(|defined| {
        (level, written): (Lvl, TmId),
        (level, written): (Lvl, TmId),
        (levels, written): (&[u32], &[bool]),
        (lines.iter().filter(|l| l.shown).flat_map(|l| l.value))
        (long, cut, false)
        (met > most && !(stays && is_read)).then_some(left_out)
        (named != there).then(|| (moved(named, [depth, all.len() as u32], &back), lets))
        (named, wholes)
        (names.into_iter()).for_each(|name| d.claimed.push(Claimed { name, is, told }));
        (names.scope()).show_prefixes(&copier, &asked, &[], |names, floor, beside, t| {
        (names.unwritable.iter_mut().skip(n as usize)).for_each(|it| *it = false);
        (names.variables, names.unnameable) = (variables, unnameable);
        (none || term.nodes().filter(written).count() == places).then(|| term.into())
        (noted - yes <= MOST_BINDERS_LEFT_OPEN).then_some(yes)
        (number, Held(self.lin.clone()))
        (of, is): (AtTheEnd<'_>, InARecord),
        (of, place, checked): (String, u32, Span),
        (open, named): (meta::Undetermined, bool),
        (over, is): (u32, InARecord),
        (over, mut t): (u32, TmId),
        (over, t): (u32, TmId),
        (over, t): (u32, TmId),
        (over, t): (u32, TmId),
        (part, at): (Val, Span),
        (part.print().into_text(), part, unnamed)
        (pens, LiveNames::of(self, st, el))
        (pens.hover_text(names.scope(), el.terms(), (depth, t), &at_sight)).0
        (place, names): (Option<&WrittenAt>, &crate::live_scope::LiveScope<'_>),
        (print, term): (&Part, TmId),
        (record, job): (RecordTerms, usize),
        (record, types): (&RecordTerms, &[(TmId, u32)]),
        (refusal, shown)
        (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        (said, beside, bound, whose)
        (said, could_unfold)
        (said, place)
        (seen, metas): (seen::Seen<'_>, &meta::MetaCxt),
        (self.deciding.as_ref())
        (self.display.leaves_some_behind).then(|| {
        (self.display.made_for(lvl))
        (self.forms).get_or_init(|| unfold::HeldByLets::at(cx, el).into())
        (self.free_way(Some(cx), name)).filter(|text| {
        (self.may_be_a_misspelling(tok)).then_some((sort, Some(near), c))
        (self.named_bare(&binder.name, None)).of_an_instance(binder.instance)
        (self.nearest(MOST_LEAVES_ASKED)).any(|leaf| leaf.names.borrow().contains(&level))
        (self.nearest(MOST_LEAVES_ASKED)).find_map(|leaf| {
        (self.nearest(MOST_LEAVES_ASKED)).find_map(|leaf| {
        (self.not_admitted.borrow_mut()).get_or_insert_with(|| Box::new(refusal.clone()));
        (self.opened_here().iter().map(|o| o.name.as_str()))
        (self.postponed.of_jobs.borrow_mut()).insert(el.nf_jobs.len(), kept);
        (self.read.into_inner().or(self.built.into_inner())).unwrap_or_default()
        (self.seen.terms_given(gl, passes))
        (self.seen.texts(name)).find(|text| {
        (self.shown_as.iter())
        (self.src.get(site.start as usize..site.end as usize)).unwrap_or("")
        (self.surface.innermost_first_by_id().into_iter())
        (self.surface.innermost_first_by_id().into_iter())
        (self.were_in_hand.iter().map(one))
        (self.whose_blanks(shown).then(self.not_in_scope(shown))).then(form)
        (self.written.calls.borrow_mut()).extend(as_built.map(|_| noted.clone()));
        (self.written.opened.borrow_mut()).extend(shown.map(|shown| (level, shown, depth)));
        (self.written.parts.borrow_mut()).push((level, written, self.lvl().0));
        (self.written.parts.borrow_mut()).push((level, written, self.lvl().0));
        (self.written.wholes.borrow_mut()).push((level, written, self.lvl().0));
        (shown, metas.not_in_scope, print)
        (shown, names)
        (shown, names)
        (shown, place)
        (sides, more)
        (sort, near, c): (SortRef, Option<String>, GlobalId),
        (spec.opened.iter().map(|it| it.1))
        (st.steps_left() / 16 >= left).then_some(())?;
        (t, asked): (TmId, &WrittenHere),
        (t, depth): (TmId, u32),
        (t, mut ty): (TmId, Val),
        (t, of): (TmId, Option<&Val>),
        (t, over): (TmId, u32),
        (t, pieces): (TmId, &[Val]),
        (t, ty): (TmId, Val),
        (text, found)
        (text, unnamed, print)
        (there.find(|tok| !tok.kind.is_virtual())).map(crate::message::Place::of)
        (ty, tele): (&Val, &Tele),
        (ty, values): (Option<Val>, [Val; 2]),
        (typed != t).then_some((names, typed))
        (UnderivedWhy::Refused, "had its derived definitions refused when it was declared — that declaration's own error says which and why — so none of them can be used".into())
        (v, t): (Val, TmId),
        (whole, waits_for): (String, Vec<String>),
        (why, places)
        (wide, wide_values): (&[usize], Vec<WideValue>),
        (written, env): (&WrittenAtALeaf, Env),
        (written.iter().copied())
        )
        )
        )
        )
        )
        )
        )
        )
        )
        ) -> F,
        ) || matches!(ts.get(node), Tm::CofEq(..) | Tm::CofAnd(..) | Tm::CofOr(..));
        ),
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
        )]
        )]
        )]
        )]
        )]
        *clause = covered_by.or(*clause);
        *self.written.hypotheses.borrow_mut() = Some(Rc::new(HypothesesAbove {
        ..Unfolding::Nothing.into()
        .collect();
        .filter(|whole| {
        .in_a_text_that_binds(Box::new(move |n| seen.the_group_binds_or_labels(n)))
        .map(|(tree, it)| ((tree, it.from), (it, std::cell::OnceCell::new())))
        .map_or(AtSight::Other, |it| AtSight::Folded(it.0))
        .or_else(|| (terms.clone().find_map(|term| by_a_let(term))).map(|(x, d)| (Some(x), d)));
        // ([`ContextNames::records`]): a λ that is the function's argument then tells its own variables' types, and what comes of the call tells its record.
        // ([`Self::free_way`]'s test, with no context: so whatever the declaration binds anywhere counts)
        // (`[ ]` is what stands there anyway: nothing to tell)
        // (`below`: the level below which `let`s are named; `a_graph`: read as a graph, in which only their definitions are named)
        // (`ContextNames::parts` of the comparison whose sides are being printed; empty between two)
        // (`Type 0`, `𝕀`) would otherwise be free. THE RULE for this type: every function of `Cx`
        // (`⟨?a, ?b⟩`, `[φ ↦ ?a]`), so they end it too. The printer puts a space before the cut's
        // (a case of an `elim` cannot name what the `elim` matches)
        // (A definition to whose module no path leads from this file is stated as a term states it. What is advised for one that this module may unfold is then
        // (A definition to whose module no path leads from this file is stated as a term states it. What is advised for one that this module may unfold is then
        // (A dotted text that no `use` line gave is one that antt made under a declaration of this module, `ve.@3`, `f.@where.go`, and no text can
        // (a face and a point of the interval are read by their forms)
        // (a field whose projection function was refused has no item to be known by)
        // (a fresh `postponed`)
        // (a function in hand has no line: the text writes it by its own name, applied)
        // (a goal's blanks can bring the constant of an `unfold … in` later, so a goal always asks the `let`s)
        // (a goal's text is kept in its group's record: how each constructor in it prints is a recorded
        // (a hole of which no goal is reported: its blanks are the declaration's)
        // (a hole's own name, or `?` and a number)
        // (a host that wants every part of every part gets the first few)
        // (a later task knows no metavariable, and would print a solved one, such as a `where` function, by its number)
        // (A leaf in which nothing is noted yet is left out of the chain: so the chain is as long as the leaves that hold something, and not as the nest. What such a leaf notes LATER is not seen
        // (a level with the level metavariables solved since substituted, so a failure reads false)
        // (a long term is cut)
        // (A match can leave a variable behind a line whose type names it. It moves above that line, with what its value names, so that the lines can be copied in order.)
        // (A metavariable's arguments count, also those that the printer leaves out: its solution may come to name them. What only they
        // (a metavariable's types stand over its telescope, which may have lost variables of the context; with the text, the variables that it shows)
        // (A name that the context defines is read as a variable too, so that it comes back as it stands. It is bound beneath the marks.)
        // (a part's own description names another argument too: the edit then says which it gives)
        // (a question asked while another is noted puts that one back when its guard is dropped)
        // (a reason's levels are printed HERE, with the level metavariables solved by now substituted, as a late failure's pair is: two printed levels,
        // (a refusal that quotes an older print shows it as stated)
        // (a scope here: the names of a comparison's own context; what stands at the head of each variable's type; [`telescopes_in`]; and
        // (A side that is too large to write out is printed as far as it was written out, where the sides are printed under a cap. Nothing else is done
        // (A side that was too large to write out names `let`s. It is not computed, as when it was not shown at all. Any side may name one that holds the constant of an `unfold … in`.)
        // (A solution may come to hold what a recursive call gave. That is shown as the call, which wants the line of a function that is hidden here.)
        // (a text that is cut writes every implicit argument of the leaf in which it is cut (`antt_text::show`); so both sides are written in
        // (a text that is read more than once has a blank for each reading, and some needed no guess)
        // (A type is computed after the task if nothing in it is open. A read-back leaves solved levels as it finds them.)
        // (a type that is a `let`'s name tells the printer what the `let` stands for)
        // (A type that is shown as a term has no braces, so a line names the field's implicit arguments beside it.)
        // (a value the reader did not write: which `_` it is and where it got the value)
        // (a variable that the text goes on to use was meant as one: `zeros`, `zero'`)
        // (a whole name: `?3` is not found inside `?32`, nor a hole's own name `?a` inside `?ab`,
        // (Among these an argument of a shown call that nothing tells is chosen. Each has a line in this record, with its name and its type, whether or not
        // (an empty stretch holds no text either: what a host built at no place of its own)
        // (and each is read on its own)
        // (and the lines of the `where` blocks of the clauses that the hole stands in)
        // (and, when asked, the unsolved metavariables and level metavariables the two sides show,
        // (antt's lexer refuses control characters; another front end's text is not lexed)
        // (as [`Self::render`]'s own printer is made)
        // (as a tree it may be of any size)
        // (as in a term: where no path leads from this module to the item's own, it is stated through a module that passes it on, or in the mark)
        // (as the words had it: the module's name, and then the operation's as it is shown)
        // (Beside a side that stays as it is quoted, the other's normal form tells something only if the two have different heads as quoted: `T (leb 3 2)`
        // (but a finished refusal keeps its place, as in [`Elab::deciding`])
        // (by halves: every count up to the true one says yes)
        // (by the place and the rule's text)
        // (by what the prints show: a variable that is left out of a metavariable's arguments is not mentioned there)
        // (each beside the text by which it was told apart and put in order when the names were strings)
        // (each mention that `who` makes is recorded as a place too, in the order made)
        // (each name is asked about once: many blanks under many unnamed binders ask about the same names over and over)
        // (each shown term is walked once: asking every hidden binder of every shown term is quadratic in the depth)
        // (each with its name between backticks, by which they are told apart and put in order, as they were when the names were strings)
        // (each with its record's place in `records`)
        // (each with whether it touches the word before it, as a projection does)
        // (going through the list and its pairs counts no step)
        // (granted as [`tidy`]'s rewriting is: by the term's size, and no more than a sixteenth of what the declaration has left)
        // (Held names go from the first that `cx` lacks, or that was held after a step that `cx` lacks. If that one was held before a shared step, go back to it and replay
        // (how many lines of this goal have lost the whole grant, and a sixteenth)
        // (If the calls as built do not serve for all of `t`, it is gone through anew: an inner call that has been put would hide the value around it.)
        // (in `{x}`, short for `{x = x}`, the name is the signature's, so it is no misspelling)
        // (in full if either is cut here too, as in [`Self::shown_together_naming`])
        // (in the value of the `let` at a level, or of one that it names and no text can, such as the tuple that a pattern takes apart)
        // (Inside `module _` blocks the whole path of an item of the module may mean another thing than its bare name: the item as other modules see it.)
        // (legibly: a solved implicit shown as its solution, not as `?m`; an earlier case's hole
        // (likewise, of a boundary's comparison: the variables that count as written)
        // (made where the first place is named: most refusals have no reason of the solver's, and the map is read off the whole text)
        // (many names come of one value: its fields are read once)
        // (no module is set while antt's built-in texts are checked, so the question is not asked of them)
        // (no whole token of the file's lies in it: a term inside the raw body of imported syntax)
        // (nobody can mark a definition of a native extension's module)
        // (none of an instance: most texts come to those by the definitions that take the instance)
        // (Nor does the function in hand get a line: the text writes it by its own name, as it writes any declared thing.)
        // (not among `wholes`: a computed form asks no place, and a record of another type can be the same value)
        // (Of a tube in a face the assumptions are not told: in the `x ≡ y` spelling the face's equation is on a dimension
        // (Of an induction hypothesis that no pattern has named it is said whose it is, if that is known, and else nothing: the text has no place to name it. Nothing is
        // (of an induction hypothesis that no pattern has named, only whose it is, where that is known: the advice to name it on the left does not fit)
        // (Of no other type: a print asks for a variable's type only where the variable is applied or projected from.)
        // (of the two sides alone: that one of `more` is cut is no ground to write the sides otherwise)
        // (one that was too large to write out whole is not computed)
        // (only [`ShownMetas::note_as_recorded`] lists a solved level metavariable, one solved to
        // (printed as read back, not through `show_val`: it may never be shown, and a cofibration
        // (put back before a step is counted: a tactic may catch the end of its steps and go on)
        // (read off the faces as the context keeps them: no definition is looked at)
        // (stops at a message's cap: a side or a face's value can be a compiled case)
        // (Strings, of which words are made and chosen below and after the task: so the plain print, as of a part that is made into a string)
        // (the answer goes by how the term prints, whether or not it is then shown)
        // (the binders that text can name, once, innermost first, for every level filled: the order
        // (the blanks in a `let`'s value are not filled in for a later task)
        // (The call may itself name such a variable: an implicit argument that the clause passes over, which the value names too. It is listed where it names FEWER: none that the value does not, and
        // (the contexts of one refusal's terms lie one beneath another: the longest holds them all)
        // (the copier writes such nodes of its own too, `_` for one)
        // (the edit is for what the refusal itself names)
        // (the field to which `labels` lead from `head`: the names of its implicit arguments, and its type)
        // (the first side alone: in the second, what the call has, a blank is what the call writes)
        // (The function itself stands as a variable meanwhile, with no binder in the text: the text writes it by its own name, unless a nearer binder of that spelling hides it.)
        // (The graphs of one record have one grant among them: see `shown`. Each type that comes to its graph has lost a try or two at its tree, of
        // (the innermost first, should the readings run out)
        // (the jobs are run after the task, when its layer is gone)
        // (the last argument first, as a declaration's indices count its parameters)
        // (the lines whose types are computed after the task: those that are too wide, and those that the declaration's own text binds)
        // (the name as data too: what the refusal asked for)
        // (the name as data too: what the refusal asked for)
        // (the net of `Part::tell_apart` for two sides that are printed here: `one` and `other` are the prints of `terms`)
        // (the places in `fields` of the parents)
        // (the places named, as data: ALL of them, where the text stops at four and at three)
        // (the places of `t`, as a tree, at which a listed node stands)
        // (the readings of a text that is read in several cases are joined by their texts, which are the rule's)
        // (the record shows a function by its own name, or has a line that says which function it is)
        // (the shortest first, and one job for the entries that have one value in one context)
        // (the term as printed: an earlier case read back as what it computes to can bring in
        // (The two sides of a refusal are printed by one assignment: either's names are both's. Where a third print is added, the first's are kept: the sides come first.)
        // (the type as it can be written at this place: the advice is to write the constructor behind it)
        // (the values that the boundary prints as terms)
        // (the wide ones first and the innermost first, since they share their steps)
        // (These lines and the fields' below have one grant among them. A type that takes more than a line's share is shown by its beginning.)
        // (those that this module may not unfold, by the module that declares them)
        // (to depth 300, as the names are checked: it is a pass over the context)
        // (too long to show, and not by what it repeats)
        // (Two constructors that share a name share their whole name, and the header's texts go by that name: so each of them may be the other's. Such a one is written
        // (two derivations of who is writable by what — the surface scope's and the live names'
        // (types zonked: a metavariable split or pruned from another is typed at its siblings,
        // (what a host built stands in no text)
        // (what a name means where the declaration stands, so that a variable which no text can write is kept off it, as a goal's display keeps it; the printer
        // (what is computed later can show what those values mention)
        // (what is printed later by these names is a text of this record too: the normal form, a line that is filled in)
        // (what stands in a term that was read for a host is printed by the names that are lent to that term)
        // (What such a call unfolds to may be too large to write out where the call is not: `slow 22`, or the top of a tower in which each names the one below twice.)
        // (what the last reading as a tree had written out when its steps were spent: a line shows the beginning of that)
        // (What the text writes for what it cannot write, as it reads now: asked once for the whole record, when first wanted. Reading it counts steps.)
        // (where the two have an item at different levels, both levels are to stand in the sentence)
        // (whether the level is HIDDEN is not read off `cx.display`: that holds what later steps of
        // (while a finished refusal is noted nothing takes its place: whatever is asked or worded meanwhile serves only what
        // (With nothing open, no failure and no goal, what follows reports nothing, yet it walks every metavariable of the task, and a match comes here once for each case.)
        // (With what the text writes put for what it cannot write: matches §20.7a. That reads values back, which a task at a limit cannot do.)
        // (with whole paths and no `where` function's name, so that what the elaborator goes on to do hangs on no word of the file)
        // (Without a bound one type can take the recording run to the task's limit, which costs the declaration all its types.)
        // [`Entry::value_is_spare`], by level
        // [`SHOWN_STEPS`] steps each: so a reading is charged a sixteenth of the grant at the least, and a record with hundreds of such lines does not cost its declaration
        // [`unify::Constraint::cannot_be_written`], or, for `obligation` below, which variables the text writes)
        // `(f x) y` begins at `f`. An unmatched bracket is completed from the tokens just outside the span.
        // `?a-b` or the printer's `?a'`. A hole's own name may hold any character the lexer allows in a
        // `at_its_place` without what is unfolded there, and also: how many binders are left, how many of those are the context's first variables, and the binders' levels
        // `LiveScope::print_prefixes` says of a text over fewer than all the binders; a
        // `t`, a type or a term closed by Πs over the telescope of `e`, under that telescope: its leading Π binders are peeled (one per
        // `⟩` and `]`: a name may hold them, but the printer writes them with no space after a name
        // A binder whose type was an open metavariable when its facts were taken is asked again for its record: a fresh replay would have it by now, and names that are
        // A bracket is no part of the term that it encloses, so the span of `f (g x)` ends at `x`, and that of
        // A comparison's place, and a term of its context with what the text there writes put for what it cannot write (matches §20.7a).
        // a compound level: a text printed as recorded still writes it; say what it was solved to)
        // a constraint's two sides printed in its own context and branch
        // A definition that no text here can name is shown by its value: a `_` that the match's index equations solve, a `let` that a nearer binder hides.
        // a dimension is also a variable an assumed face may have decided, so a type naming one
        // A face's value that names a variable which no text can write (a hypothesis of the recursion, its `Below` record, an equation's proof) cannot be pasted back. Such a face is listed by the
        // a hidden binder that something shown mentions is shown after all, and so is what its type and value mention
        // A hint that MAY bear. That the type is stuck is known; that the cure is to make it compute is not: the text that is checked against it may
        // A hint that MAY bear. That the type is stuck is known; that the cure is to make it compute is not: the text that is checked against it may
        // A kept value is read where its line's type is expected, and a face's value where the goal is: the printer is told so, and finds the record of a literal there.
        // a one, the first in time is worded and told alone, as ever.
        // a shown binder's type, and its value when it is a definition (an entry whose
        // A term that a late refusal quotes, as a part of its message: so the report lists it among the sentence's terms, and another front end prints it its own
        // A term that is the definition of one is named too.
        // A type that is too large with the `let`s named is read as the graph that it is, and the graph is taken if its text is whole. A print costs what it
        // a type with nothing in it that could unfold or reduce (no definition, metavariable,
        // A variable that has a line here, with its name and its type, tells that type in every text of the record, whether or not the
        // against `Unit {?ℓ}`. Under one head, `a ≡ ?0` against `b ≡ c`, it would only unfold that head on one side.)
        // against its boundary in its own context, outside the clause's scope, where more would be untrue of the clause's own variables.
        // an anonymous binder nothing mentions prints as `_` (a name is set aside for it all the same if something mentions an
        // and proof binders never are), read back in the whole context as the context holds them
        // as the hole, here and in every term below)
        // asker's must be found in the asker's term, or be seen to be a dimension by a path that is applied at it; else nothing is said.
        // back from a deep value prints under the task's stack budget, caught with the task
        // be what is wrong, as a constructor written where an argument too many shifts the others. So the hint does not lead the refusal's lines: the refusal's own sentence,
        // be what is wrong, as a constructor written where an argument too many shifts the others. So the hint does not lead the refusal's lines: the refusal's own sentence,
        // behind its data type, as in a term that is printed. So is one that no path leads to, if its type is passed on.)
        // below does not apply: quote the span's own text, joined onto one line
        // binders no step accounts for
        // binders)
        // borne out, and leads ([`crate::message::Message::a_trial_bore_the_hint_out`]). Where no trial is run (a signature, a `data` or `record` declaration, a `mutual` block), it
        // borne out, and leads ([`crate::message::Message::a_trial_bore_the_hint_out`]). Where no trial is run (a signature, a `data` or `record` declaration, a `mutual` block), it
        // by the names a goal here would use (the binders the body can write as written, the
        // claim model — must agree, or a line's name and its note would describe different
        // cofibrations at the depth they were kept at
        // constructor in it prints is a recorded read (crate::incr, `ReadKind::ConShared`)
        // context each time was quadratic in the nesting)
        // context is the elaborator's own work, and a binder whose type costs the kernel nothing
        // counted read-back that keeps only those as metavariables, as `Elab::shown` makes for the
        // cut, what is large is written. After the `let`s: a name that the author wrote says more than what it stands for, and what it stands for may name a variable
        // declaration ends, and come out cut only then, when the other texts stand: so it is not listed either.
        // each level's written `let` value (its innermost surface slot's term), in one pass over
        // eliminator: only type formers, constructors and term variables) is its own normal
        // environment slot holds something other than its own variable; dimension, cofibration
        // every term of the record printed in one pass over the scope (linear in its depth, but for what
        // every text of a goal record is capped at crate::report::GOAL_CAP: print no further
        // form: nothing to compute and nothing to say (an empty reason), unless it is to be laid out
        // from the leaves that began inside it before.)
        // full, or the first place where the two texts differ could be an argument that only one of them writes)
        // function's own call there ([`PFace::call`]), if that names fewer such: `i = 0 ↦ g (n2 (n1 t))` for `λ y. twice ht y` (matches §16.6 (b)). By this record's own means: the walk that decides below who
        // gets a line, and `writable`, by which a line is marked "not in scope". (A definition that no text can name is shown by its value, and is no such variable.)
        // gives the levels their names first)
        // has nothing for display tidying to compute)
        // holes of its own, listed after the others; and the hidden entries standing for holes)
        // is cut short: `print_prefixes` clears the list then. A line that holds a metavariable may be filled in when the
        // is not plainly normal even when structural
        // is sorted)
        // is sought to add to it)
        // It is a print's work: the rewriting costs the declaration no step, and past [`BY_VALUE_NODES`] or [`BY_VALUE_ROUNDS`] the terms stay as they were kept, and the names keep their lines.
        // kept live tell what names replayed afresh do.
        // Last, the names that the text writes there for what the telescope leaves out, a `let` above all: in what is shown each hides whatever else is so spelled.
        // Leading ones at a declared record with no field and no parameter are left out if the rest of the type does not mention them: antt fills them in.
        // left side first, and the two sides of a comparison of values as parts of a message)
        // marker's first character, `…`, is one a name may hold)
        // marker; a name directly followed by the marker counts as ended all the same, since the
        // mention goes when the record is filled in at the declaration's end: [`Elab::record_anew`].)
        // moot once the declaration is rejected)
        // name, so it ends only before a character the lexer does not allow in a name. Two exceptions,
        // names for printing: the declaration's level parameters, then the level metavariables, a
        // never leads.
        // never leads. One finding does not print it, and leads its own advice with the line: `match-no-step-solves-the-equation`. (It is taken out again only where it is about a native operation and the note under the refusal says the same.)
        // no line that the file cannot write.)
        // no line that the file cannot write.)
        // node's context rather than settled anew (one print per node: settling the whole
        // non-definitions (a definition the body cannot name — the compiler's own — takes a name
        // not all that the value does.)
        // one step for each local bound: extending a
        // only when a printed term mentions it, like an anonymous binder)
        // other refusals (s5 §5.10). Nothing to do while no `_` has been decided.
        // Pair `k` has two new variables, its marks: the one at level `depth + k` is put for its value, and the one at `depth + n + k` is read back where the place has another type.
        // per level, from its ENVIRONMENT slot (nothing forced): what the rebuild must bind there;
        // quadratic): the lines' types and the goal at full depth, kept values and assumed
        // read, crate::incr, `ReadKind::ConShared`)
        // reader can write it. None where a text of the record
        // reading is the text of the strings here ([`Part::plain`]). `full`: with nothing left out, as `told_apart` prints.
        // rest primed around them); inside the elaboration task (we hold its store): a term read
        // said of a binder beneath the place, which is no variable of the place: of the asker's the refusal says that its terms stand beneath it.)
        // Sets `parts` for `c`, and gives the variables that the text cannot write. Of a boundary's comparison only those that a pattern takes apart are told. The compiler of matches holds a case
        // So is a type with a definition or a declared record at its head: the whole type says what the head said, and the arguments too.
        // solved one named by its solution where that can be a name (`level_names_as_solved`):
        // Some failures are no last word on the text ([`ElabError::is_a_last_word_on_the_text`]), and the session goes by the first error. Where there is such
        // something is chosen: so no line comes or goes by a choice.)
        // something shown mentions): named for this record, after everything else
        // spine entry), and the rest is printed by their names
        // split off the blank's goes by the names of the blank's own, so all the lines on one blank agree. One that stands for no blank keeps its binders' names.
        // step the same — hiding is the `Hide` step's to apply)
        // substituting levels in the values printed here would walk them and count as steps
        // task comes here once for a signature and again for the body)
        // term printed on its own copies the settled names, and a line per binder would make that
        // than that (a 100,000-arrow goal type is not printed whole and then cut)
        // that a later binder hides. Not under an earlier case or its hole: what makes a term legible there walks it as a tree ([`tidy::tidy`]).
        // that adds a kernel binder (`k.bind`, `k.define`) starts with one step
        // that the author never named.)
        // The binders beneath the place that the kernel's terms mention. The kernel hands back names alone, and a dimension is written with its type. So one that is not the
        // The closed type `t` of `e`, with the binders of its telescope named so; and the names of those that are out of scope at the blank. A metavariable that was pruned or
        // the comparisons that waited and then failed: each a located error, one for a place, in the order of the text (the unsolved list is
        // the faces the term at the hole must extend, each read back already, at this depth,
        // The fields of each record that the declaration's own text binds, the last first, and of a field that is a record, its own.
        // the lineage hid too, and a context descending from an earlier step must replay this
        // the lines shown here that the rule leaves unnamed (hidden or anonymous binders that
        // The names of the variables of the context at a blank's place, by level, as the text at the blank writes them: [`unify::named_as_the_text_does`], as a comparison that
        // The names that `open` lines brought and that the text at the hole can write, each with the head of what was opened and its type.
        // the names that the context displays, and its `let`s — kept live from the previous
        // the partial element the filler must extend, face by face
        // The record's later prints are told the same (`Session::normal_forms`).
        // the shared steps after it.)
        // the shown lines' types
        // the shown terms whose mentions are still to be read, and the lines that are still to be listed
        // the signature qualifies: its definitions were generated and refused
        // the slots rather than a search per line, which is quadratic in the depth
        // the step limit.)
        // the steps cx adds, newest first, down to one already replayed (or the root)
        // the terms at full depth whose mentions decide what is shown: the goal, the faces and
        // the text may land in the declaration's report (a note), hence in its record: how each
        // the texts whose check waits for a hole stand with its goal (§5.2). (Set, not added to: a
        // The value of each `let` that a type names, read as the goal is, so that the forms computed after the task see what a match has solved. One grant of steps for all of them.
        // The whole type of a function, a path, a tuple or a subtype, which has just been read back for its line, is told to every print of this record, the later ones too
        // The written `_` whose decided values `v` shows, for a late refusal's legend: a second,
        // The written `let`s are shown by their names, as the context's own lines show them (`written_let` below): in a line, those that stand above it.
        // Then the names that are left for the telescope's proofs, in their order: no term shows one, but the printer must not give a proof a name that a variable has.
        // then what each unsolved level metavariable that they show stands for, each once, in the order printed, and the same as places)
        // tokens another front end minted are names only, in no order of place, so the search
        // tokens joined by spaces, except around the punctuation that is written tight
        // under its face: (cofibration, value), printed by the same names
        // unnamed binder inside it: `LiveScope::name_late`)
        // waited names its own. A variable that no text there can write is kept off whatever its binder's name would mean there. With each name:
        // way. It shows a stuck eliminator as the call that left it, as every other refusal's terms do, and its plain
        // what a goal lists on its own account besides the writable binders: named
        // What is read back from a value has seen through it, so this is for the terms that are kept as terms. `kept` stand at `depth`, and move to the whole depth.
        // whether the lines are to say that the variable is out of scope, and whether the text writes it. `root`: the metavariable that was made for the blank. None if it stands for no blank.
        // which has the type, does, or its advice where it has some. Where a trial run with nothing but this definition added to the line is refused no more, the hint is
        // which has the type, does, or its advice where it has some. Where a trial run with nothing but this definition added to the line is refused no more, the hint is
        // which may be solved by now)
        // with that term.)
        // write it.)
        // writes: so a type whose size lies in what the text leaves out is shown as one would write it, whatever its tree. Where the text would be
        [self.seen.prefix(), self.toks.declared(self.src, t)].concat()
        ];
        _ => None,
        _ => None,
        a_byte.saturating_mul(self.hover_cap().0 as u64 + 1)
        a_mark: bool,
        actual: &Val,
        all.into_iter().map(|w| w.map(|(name, _)| name)).collect()
        also_generated: bool,
        always: bool,
        anew: &Reprint,
        annotated: Option<TmId>,
        antt_terms::syntax::MetaId,
        anything.then_some(Reprint {
        are: [crate::matter::SideIs; 2],
        arenas.flat_map(of).filter(bare).collect()
        as_built: Option<[TmId; 2]>,
        ask(&Asking {
        ask(&at, st)
        ask: impl FnOnce(&Asking<'_>, &mut Reader<'_, '_>) -> R,
        ask: impl FnOnce(&mut Reader<'_, '_>, &WrittenHere) -> R,
        asked
        asked: &WrittenHere,
        asked: &WrittenHere,
        asked: &WrittenHere,
        asked: &WrittenHere,
        asker: Asker<'_>,
        asker: Asker<'_>,
        asker: Asker<'_>,
        assert!(
        assert!(
        assert!(
        assumed.push((clause, self.k.lvl().0));
        ast.span(node).holds_in(self.src).then_some(())?;
        ast: &'a Ast,
        At {
        At {
        At {
        At { span, about }: At,
        at: &Asking<'_>,
        at: &Asking<'_>,
        at: &Asking<'_>,
        at: &Asking<'_>,
        at: &Asking<'_>,
        at: &Asking<'_>,
        at: &Theory,
        at: At,
        at: At,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        ats: impl IntoIterator<Item = At>,
        barred: bool,
        Beginnings { bound, before }
        below: u32,
        below: u32,
        below: u32,
        beneath: &[(Name, LevelKind)],
        binder.takes(label, self.text(label.tok))
        binders.extend(asker.bound.iter().map(|b| b.0));
        binders: impl Iterator<Item = &'b ImplicitBinder> + Clone,
        binds: bool,
        blank_that_binds(&self.surface, &self.display, terms, lvl)
        bound.ok().flatten()
        bound_in: BoundIn,
        brief
        brief.insert_str(0, &String::from_iter(before.take_while(|c| *c == '(')));
        by: Option<Name>,
        call: Span,
        cap: Option<usize>,
        cap: Option<usize>,
        cap: Option<usize>,
        cap: Option<usize>,
        cap: usize,
        capped: bool,
        capped: bool,
        capped: bool,
        caught(st, |st| {
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        compared: crate::matter::Compared,
        const KEPT: usize = 16;
        const KEPT: usize = 16;
        const LINKS: usize = 8;
        const MOST: usize = 24;
        count: impl Fn(DefId) -> bool,
        covered_by: Option<Span>,
        crate::elab::count_the_way(noted.as_ref().map(|noted| *noted == through_every_binder()));
        crate::live_scope::LiveBinder {
        crate::live_scope::LiveScope::new(
        crate::matter::clauses::Open {
        crate::matter::NamedItem::made(None, None, name.to_string(), false)
        crate::matter::NamedItem::made(None, None, shown.to_string(), false)
        crate::matter::NamedItem::made(whole, module, spelled, a_mark)
        crate::matter::NamedItem::sharing(Some(whole.clone()), module, spelled, false)
        crate::matter::Quoted::of_the_source(in_a_text.then(on_one_line))
        crate::matter::Quoted::of_the_source(in_a_text.then(|| self.source_of(t)))
        crate::matter::Quoted::of_the_source(Some(text.to_string()))
        crate::matter::reason::Clause::ConstantOfAForm {
        crate::matter::reason::StandsFor {
        crate::matter::reason::Stretch {
        crate::message::Parts,
        crate::message::Place::new(self.src, lines, at)
        cx
        cx
        cx
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        Cx {
        cx.as_the_text_writes(self, st, t)
        cx.asking(self, false, |at| {
        cx.show_term(st, self, t)
        cx.surface = self.surface.cons(id, None);
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: Option<&Cx>,
        cx: Option<&Cx>,
        cx: Option<&Cx>,
        cx: Option<&Cx>,
        d.guest = Some(Rc::new(AGuest {
        d.hypotheses_of.extend(whose.into_iter().map(one));
        d.passed_over.extend(blanks);
        d.sections_places.add(lvl);
        d.unnamed_hyps.extend(run);
        debug_assert!(
        debug_assert!(
        debug_assert!(lvl < n, "facts of a binder not in the context");
        decided: bool,
        decided: bool,
        decided: bool,
        decided: bool,
        decided: bool,
        decided: bool,
        DecidingGuard {
        deeper: Option<(Vec<LevelKind>, unfold::HeldByLets)>,
        defined.drain(..defined.len().saturating_sub(8));
        defined.extend(names);
        definition_in(st, self.k.env(), self.k.lvl().0, lvl)
        depth: u32,
        depth: u32,
        depth: u32,
        derived::free_levels(at.ts, call, noted, &mut |level| {
        derived::free_levels(el.terms(), goal, kinds.len() as u32, &mut |l| {
        derived::free_levels(ts, *t, depth, &mut |l| _ = named.insert(l));
        derived::free_levels(ts, marked, marks.depth, &mut |level| match level < depth {
        derived::free_levels(ts, named, depth, &mut |l| {
        derived::free_levels(ts, outer, depth, &mut |l| {
        derived::free_levels(ts, t, over, &mut |l| named.push(l));
        derived::free_levels(ts, t, over, &mut |l| {
        display.wholes.push((level, whole));
        drop(noted);
        e: &Denied,
        e: &Denied,
        e: &Denied,
        e: &Denied,
        e: &meta::MetaEntry,
        e: &unify::UnifyError,
        e: crate::ast::TmRef,
        e: Denied,
        e: Denied,
        edit.into()
        edit.into()
        el.names_of_prints.set(Some((el.seen, here, names)));
        el.note_reads(st);
        el.seen.printed(t);
        el.seen.printed(t);
        el.seen.printed(t);
        el: &'e Elab<'a>,
        el: &'e Elab<'a>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'a>,
        el: &Elab<'g>,
        el: &Elab<'g>,
        el: &Elab<'g>,
        Elab {
        ElabError::of(span, finding(undetermined))
        elaborated: AsElaborated,
        elaborated: AsElaborated,
        else {
        else {
        env: Env,
        error::Legend,
        error::Legend::new(
        error::Legend::of(
        error::Legend::of(said, related)
        error::Legend::of(said, Vec::new())
        error::Legend::of(said, Vec::new())
        error::Legend::of_checked(said, asked, || {
        error::Related::Introduced {
        expected: &Val,
        expected: &Val,
        extra.iter().for_each(|(t, d)| note(*t, *d, &mut fresh));
        f: Val,
        faces: &[GoalFace],
        faces: &[GoalFace],
        fallback: Span,
        fallback: Span,
        fallback: Span,
        few.filter_map(|&l| Some((Lvl(l), self.blank_that_binds(terms, Lvl(l))?)))
        fields |= matches!(node, Tm::Proj(..) | Tm::Rec(_));
        finding: impl FnOnce(
        finding: impl FnOnce(Box<crate::matter::clauses::Undetermined>) -> F,
        first: &Val,
        first: &Val,
        for &(l, value) in defined {
        for &(p, _) in metas.zonk_level(l).summands().1 {
        for &(ty, level) in types.iter().filter(|it| read_again::is_small(ts, it.0)) {
        for &d in met {
        for &d in met {
        for ((_, value), by_its_call) in faces.iter().zip(&by_its_call) {
        for (_, t) in &reqs {
        for (arrows, piece) in pieces.iter().enumerate().rev() {
        for (at, (line, (ty, value))) in record.lines.iter().zip(now).enumerate().rev() {
        for (at, line) in record.lines.iter().enumerate() {
        for (c, g) in faces {
        for (entered, cx, ty) in hovers {
        for (goal, ((is, quoted), (t, names))) in sides.into_iter().zip(printed).enumerate() {
        for (id, e) in failed {
        for (job, _) in (self.side_jobs.iter_mut().zip(as_quoted)).filter(|(_, it)| *it) {
        for (k, (at, labels, implicit, ty)) in fields.iter().enumerate() {
        for (k, (pair, _)) in (0..).zip(&pairs) {
        for (k, (w, touches)) in words.iter().enumerate() {
        for (k, one) in long.into_iter().chain(short).enumerate() {
        for (k, t) in &asked[..shown.len()] {
        for (l, part) in (0..depth).zip(definitions.unwrap_or_default()).rev() {
        for (l, variable, part) in private {
        for (line, anew) in record.lines.iter().zip(&mut anew) {
        for (line, mentioned) in lines.iter_mut().zip(&mentioned) {
        for (Lvl(name), [ty, value]) in defined {
        for (lvl, line) in lines.iter().enumerate() {
        for (lvl, line) in lines.iter().enumerate() {
        for (m, n) in more.shown_as.iter() {
        for (name, is) in arguments {
        for (name, kind) in beneath {
        for (named, line) in with_a_line {
        for (nth, job) in jobs.iter_mut().enumerate() {
        for (nth, job) in jobs.iter_mut().enumerate() {
        for (print, mut job) in self.last_prints.take() {
        for (side, is) in sides.zip(are) {
        for (span, name) in holes {
        for (t, over) in lets.iter().copied().chain([(goal, n)]) {
        for (text, _) in shown.iter_mut().filter(|_| beginnings.is_some()) {
        for (written, listed) in names.written.iter_mut().zip(&listed) {
        for _ in (0..8).filter(|_| !levels.is_empty()) {
        for _ in 0..64 {
        for _ in 0..given {
        for _ in 0..LINKS {
        for at in ats {
        for c in self.src[site.end as usize..].chars() {
        for d in met {
        for face in faces.flat_map(|it| antt_text::copy::conjuncts(ts, it.0)) {
        for g in &mut self.goals {
        for it in &self.info {
        for it in blanks.flat_map(|blank| &mut blank.decided_by) {
        for job in &mut self.side_jobs {
        for k in 0.. {
        for k in 0..2 * n {
        for k in 0..self.waiting.len() {
        for l in matched {
        for l in named {
        for l in own {
        for level in named {
        for line in anew.lines.iter().flatten() {
        for line in lines.iter().filter(|l| l.shown) {
        for lvl in (of_the_blocks..n).rev() {
        for lvl in 0..n as usize {
        for lvl in 0..n {
        for lvl in 0..n {
        for m in more.decided {
        for m in more.terms {
        for m in shown
        for m in shown.decided.iter() {
        for mut m in (guessed.into_iter().chain(read_again)).filter(|&m| metas.is_solved(m)) {
        for node in path.into_iter().rev() {
        for o in el.opened_in_clauses.iter().filter(around) {
        for o in in_force {
        for one in &all {
        for one in printed {
        for one in unnamed.iter().filter(|one| names.contains(&one.name)) {
        for p in more.levels {
        for p in self.levels.clone() {
        for p in shown.levels.iter() {
        for part in e.parts() {
        for part in e.parts().iter().filter(|_| self.metas.a_level_is_open()) {
        for part in said.as_slice().iter().chain(&beside) {
        for r in rows {
        for s in self.surface.innermost_first() {
        for shown in terms() {
        for side in (self.side_jobs.iter_mut()).filter_map(|job| job.side.as_mut()) {
        for spec in (self.side_jobs.iter_mut()).filter_map(|job| job.spec.as_mut().ok()) {
        for step in steps {
        for symbol in symbols {
        for tok in &toks[first..after] {
        for tok in openers.into_iter().rev().chain(within).chain(closers) {
        Form::App(..) | Form::Proj(..) | Form::ExtApp(..) | Form::Elim(..)
        Form::Call(d, _, args) | Form::Rigid(d, _, args) => {
        Form::Record(r, ..) => Some(TypeHead::Record(RecordId(st.m.outer_id(r.0).1))),
        Form::Var(level) => Some((st.meta_at(level)?, given)),
        format!(
        found
        found
        found.form = self.form_shown(cx, &written, t);
        found.form = self.form_shown(cx, written, t);
        found.into_iter().map(|(l, t)| (t, l)).collect()
        found.map(|(_, action)| action)
        found.note(&self.metas, self.terms(), t);
        found.note(&self.metas, self.terms(), t);
        found.note(&self.metas, self.terms(), t);
        full_terms(&lines)
        functions: &[(Lvl, Name, Telescope)],
        functions: impl Iterator<Item = &'a [crate::scope::Clause]>,
        functions: impl Iterator<Item = &'f FunctionInHand>,
        gl.module.shared_with(&self.modules)
        goal: Option<TmId>,
        goal: Option<Val>,
        goal: Option<Val>,
        goal: TmId,
        goal: TmId,
        goal: TmId,
        goal: TmId,
        goal: TmId,
        goals: &GoalsNoted,
        guessed: Vec<antt_terms::syntax::MetaId>,
        heads.is_none_or(|heads| named.iter().any(|l| heads.contains(l)))
        here: BroughtHere,
        here: BroughtHere,
        hidden: impl IntoIterator<Item = Lvl>,
        hidden: impl IntoIterator<Item = Lvl>,
        hole: Span,
        hole: Span,
        holed.sort_by(|one, other| one.0.cmp(&other.0));
        hovers.sort_by_key(|((at, _, of_a_name), ..)| (at.end - at.start, *of_a_name, at.start));
        id
        id: antt_terms::syntax::RecordId,
        id: BinderId,
        id: BinderId,
        id: BinderId,
        if !(refusal.message.finding()).contains(words.trim_start_matches(" — ")) {
        if !(self.metas).holds_any_metavariable(self.seen.terms(), t) {
        if !(self.record_info || self.record_projections) {
        if !(sides.iter()).any(|text| text.ends_with(antt_text::print::CUT_MARKER))
        if !(small(t) && small(ready)) {
        if !any {
        if !assumed.is_empty() {
        if !definitions.is_empty() {
        if !entries.iter().any(asks) || self.spent.get() > SHOWN_STEPS {
        if !goals.is_empty() {
        if !is_cut(&short) {
        if !job.spec.as_ref().is_ok_and(|spec| spec.lets.is_empty()) {
        if !lets.is_empty() {
        if !more.is_empty() {
        if !named.is_empty() {
        if !NfSide::all_of(&jobs, refusal) {
        if !NfSide::all_of(&self.side_jobs, refusal) {
        if !printed.ends_with(antt_text::print::CUT_MARKER) {
        if !refusal.related.contains(&related) {
        if !refused || definitions.is_empty() {
        if !self.ast.is_brought(t) {
        if !self.recording() {
        if !self.recording() {
        if !self.recording() {
        if !self.sealed_met.contains(&c) {
        if !self.seen.something_stands_by_its_signature() {
        if !shown.not_in_scope.is_empty() {
        if !sp.holds_in(self.src) {
        if !terms().all(beneath_the_place) {
        if !wide && lets.is_empty() && opened.is_empty() && !could_reduce(ts, goal, n, &is_dim) {
        if (self.def_read(c)).is_some_and(|it| self.terms().get(it.ty) == Tm::CofType) {
        if (self.metas.all_is_solved() && guessed.is_empty())
        if *v == Val::NONE {
        if a_form {
        if a_tree_is_too_large {
        if all.is_empty() {
        if alone && matches!(self.ast.get(texts[0]), ast::Tm::Sys(faces) if faces.is_empty()) {
        if asked.of_a_goal {
        if at.seen.max_steps().saturating_sub(st.steps()) / 16 < left {
        if at.written.tells_nothing() || !holds_one(t) {
        if ats.is_empty() {
        if b.waits {
        if barred && let Some(line) = self.opens_with_its_line(cx, d) {
        if both.iter().any(|it| it.0.print().contains('⦃')) {
        if capped && texts[..of_the_sides].iter().any(|(text, _)| cut(text)) {
        if could_unfold.len() > TRIED_AT_MOST {
        if cut(&one) || cut(&other) {
        if decided && !kept.is_empty() {
        if definitions.is_empty() {
        if depth < cx.k.lvl().0
        if el.has_met_an_instance() {
        if failed.iter().any(no_last_word) {
        if head.from_outside {
        if higher {
        if is_in_both(no) {
        if keep < self.applied.len() || goes.is_some() {
        if kept.len() == KEPT {
        if let ([(one, _), (other, _)], true) = (printed, open.contains(&true))
        if let (Part::Term(print), Some(term), Some(by)) = (&text, term, &found.names)
        if let [(one, _), (other, _)] = &mut texts[..of_the_sides] {
        if let [Ok((one, _)), Ok((other, _))] = &mut ready {
        if let [ty] = pieces
        if let Err(met) = done {
        if let LiveStep::Begin(levels) = &step {
        if let Referent::Con(c) = item
        if let Some((_, at, _)) = goes {
        if let Some((first, later)) = told.next() {
        if let Some(c) = directory.constructor_named(row, name) {
        if let Some(e) = refusal {
        if let Some(kept) = &self.goals_kept {
        if let Some(lifts) = &self.unfolds {
        if let Some(name) = name.and_then(|name| self.display.written_by(id, name)) {
        if let Some(newest) = &self.lin {
        if let Some(of) = o.refined_from.or(o.of_the_hole) {
        if let Some(q) = &self.deciding
        if let Some(reader) = &reader {
        if let Some(room) = &self.whole_types {
        if let Some(room) = &self.whole_types {
        if let Some(side) = &mut job.side {
        if let Some(steps) = &mut self.steps {
        if let Some(steps) = &mut steps {
        if let Some(text) = self.free_way(cx, name) {
        if let Some(whole) = shared.filter(|it| !is_cut(it)) {
        if let Some(written) = head.node.and_then(|node| self.as_the_text_has_it(node)) {
        if let Tm::Def(d, _) = terms.get(head) {
        if let Val::NONE = ty {
        if let WrittenAs::Name(l) = written {
        if levels != self.level_names {
        if long.is_empty() && asks().next().is_none() {
        if long.is_empty() {
        if matches!(self.gathers, Gather::Fillings(_)) {
        if name == "_" || (self.toks.generated(tok)).is_some_and(|(_, made)| !made.given) {
        if name.starts_with(|c: char| c.is_ascii_uppercase())
        if named && (blank || call.covers(*at))
        if nearest_first {
        if nodes > SHOWN_STEPS / 4
        if note.kind == NoteKind::TacticIdleEntry {
        if noted.any(|it| asked.rank(it.info.span) < Some(rank)) {
        if out.is_empty() { on_one_line() } else { out }
        if own().next().is_some() && sides.len() != 2 {
        if place.is_some() {
        if printed.iter().any(names_a_let) {
        if printed.len() != N {
        if read.is_none() || job.spec.as_ref().is_ok_and(|spec| !spec.lets.is_empty()) {
        if read.is_some() || (!some.get() && granted == steps) {
        if self.filled > 0 {
        if self.recording()
        if self.recording() {
        if self.restart || self.scope.depth() > n {
        if self.seen.derived_read(s).is_some() {
        if self.seen.max_steps().saturating_sub(st.steps()) <= 4 * SHOWN_STEPS {
        if self.seen.unsettles_lines(settled) {
        if self.text_key(written).is_none() {
        if self.toks.minted {
        if serves {
        if shown.is_empty() {
        if some.get() {
        if st.steps() - began > left {
        if st.steps_left() <= 4 * SHOWN_STEPS {
        if std::ptr::eq(own, root) {
        if taken < whole.len() {
        if text.is_none_or(str::is_empty) || self.parts_wanted(st, *expected).is_none() {
        if todo.len() == before {
        if unfoldable || own_prefix.is_empty() || at_home(whole, declared_as, own_prefix) {
        if whole.is_empty() {
        if whose.is_empty() {
        if why.is_empty() {
        in_a_goal: bool,
        in_operator_form(head, self.written_at(site))
        is: InARecord,
        is: InARecord,
        is: InARecord,
        is: InARecord,
        is_tidied: bool,
        is_tidied: bool,
        is_tidied: bool,
        ix: BinderId,
        job
        jobs
        jobs
        k: &KCxt,
        k: &KCxt,
        k: usize,
        k: usize,
        k: usize,
        kept.push((std::sync::Arc::downgrade(shown), job));
        kept: &mut blanks_bound_once::Kept<'a>,
        kept: &mut blanks_bound_once::Kept<'a>,
        kept: bool,
        kind: InfoKind,
        kind: InfoKind,
        kind: InfoKind,
        kind: InfoKind,
        kinds.extend(names.kinds.iter().skip(n as usize));
        kinds: Vec<LevelKind>,
        kname: Option<Name>,
        label: ArgLabel,
        label: ArgLabel,
        label: TokIx,
        label: TokIx,
        label: TokIx,
        last.insert(it).clone()
        let ((stated, a_mark), remedy) = match self.seen.out_of_reach(&name) {
        let (_, mut defined) = made.written.as_ref()?.written.defined.borrow().clone();
        let (as_built, serves) = self.put_as_built(at, st, (over, t));
        let (before, mut size) = (todo.len(), 1u64);
        let (began, asked) = (st.steps(), WrittenHere::of_a_goal(env));
        let (binds, one_by_one) = match ev {
        let (bound, before) = (
        let (by, read) = ((at.ts, at.stack), self.read(at, st));
        let (clause, defined) = &mut *self.written.defined.borrow_mut();
        let (computed_lines, their_types): (Vec<_>, Vec<_>) = (wide_lines.into_iter().rev())
        let (d, _) = st.reference(head)?;
        let (deeper, held) = deeper.unzip();
        let (definitions, refused) = self.those_that_stand_in(cx, met);
        let (definitions, refused) = self.those_that_stand_in(Some(cx), met);
        let (definitions, refused) = self.those_that_stand_in(Some(cx), stuck_on.clone());
        let (depth, at_sight) = (
        let (depth, no_entry) = (self.lvl().0, self.reach().bound_with_no_entry());
        let (depth, over) = (made.depth, levels.len() as u32);
        let (entries, built) = (&self.noted(at, st).entries, self.built(at, st));
        let (entries, read) = (&self.noted(at, st).entries, self.read(at, st));
        let (env, read) = (self.env?, self.read(at, st));
        let (fields, declared) = match terms.get(head) {
        let (filled, anew) = self.zonk_at_the_end(st, Some(sizes), t)?;
        let (forms, cap) = (
        let (head, arguments) = match st.m.view(ty) {
        let (head, at, operator) = match ast.get(node) {
        let (items, id) = (st.g.items(), |it| st.m.outer_id(it).1);
        let (long, short): (Vec<_>, Vec<_>) = (printed.iter())
        let (lvl, _, _) = self
        let (lvl, surface) = (self.k.lvl(), Some(name));
        let (made, ts) = (e.made_at.as_deref()?, self.terms());
        let (made, ts, stack) = (e.made_at.as_deref()?, self.terms(), self.seen.stack());
        let (mark, named) = match self.ast.get(t) {
        let (mut again, here) = (Again::default(), self.brought_here());
        let (mut all, mut met): (Vec<Shown>, Set<_>) = Default::default();
        let (mut at_a_limit, mut unlisted) = (false, false);
        let (mut cx, told) = (self.clone(), self.lvl());
        let (mut depth, mut lacks_before) = (0usize, 0usize);
        let (mut found, mut seen, mut at) = (Vec::new(), 0, Some(self));
        let (mut found, mut todo) = (std::collections::BTreeMap::new(), vec![(goal, n)]);
        let (mut head, mut applied) = (body, 0);
        let (mut head, mut given) = (ty, Vec::new());
        let (mut known, mut unwritten, mut a_form) = (true, false, false);
        let (mut mentioned, mut dimensions): (Set<u32>, Set<u32>) = Default::default();
        let (mut mentioned, mut walked) = (vec![false; depth as usize], Default::default());
        let (mut named, mut any) = (Vec::new(), false);
        let (mut names, mut told) = (Vec::new(), crate::hash::TextSet::default());
        let (mut names, mut typed) = (Vec::new(), WrittenNow::over(e.arity));
        let (mut opened, mut opened_left_out) = (Vec::new(), 0);
        let (mut opened, wholes) = self.written.opened_in(ts, &lets, (goal, n));
        let (mut parts, unwritable) = (WrittenNow::over(depth), |l: usize| writable[l].is_none());
        let (mut place, more) = (el.place(), self.reach().bound_with_no_entry());
        let (mut places, mut todo) = (0, Vec::from_iter((!none).then_some(t)));
        let (mut refusal, added) = (
        let (mut round, mut curly, mut white) = (open('(', ')'), open('{', '}'), open('⦃', '⦄'));
        let (mut shown, names) = cx.show_beneath(st, self, &beneath, &asked);
        let (mut shown, names) = self.show_terms_naming_as_far_as(st, el, terms, levels, cap);
        let (mut tele, declared) = loop {
        let (mut texts, names) = cx.show_terms_naming(st, self, &[t], &[], false);
        let (mut texts, names) = cx.show_terms_naming(st, self, &terms, &hyps, capped);
        let (mut to_compute, mut types) = (Vec::new(), Vec::new());
        let (mut wide_lines, mut other_lines) = (Vec::new(), Vec::new());
        let (mut yes, mut no) = (0, noted.min(here));
        let (n, blank) = (self.k.lvl().0, terms.name("_"));
        let (n, elaborated) = (self.k.lvl().0, self.as_elaborated());
        let (n, ts) = (kinds.len() as u32, el.terms());
        let (name, arguments) = match st.m.view(st.peek(ty)) {
        let (name, directory) = (self.text(tok), self.seen.directory());
        let (name, ty) = self.a_forms_type(d)?;
        let (named, blank) = (self.writable_or_generated_in(terms, true), terms.name("_"));
        let (names, lets) = self.live_names.as_mut().expect("put back above");
        let (names, lets) = self.live_names.as_ref().expect("put back above");
        let (names, lets) = self.live_names.insert(live);
        let (native, barred): (Vec<_>, Vec<_>) = barred.into_iter().partition(|(module, _)| {
        let (near, c) = or_near.then(|| directory.bare_constructor_near(row, name))??;
        let (noted, here) = (self.noted_in.lvl().0, cx.lvl().0);
        let (noted, mut stand) = (self.noted_in.lvl().0, true);
        let (of, bound_before) = ((job, &record.names), bound.len());
        let (of, shown) = ((self.seen, &self.metas), in_hand.iter().filter(shown));
        let (of_the_asker, went_under) = (asker.bound.len(), &binders[depth..]);
        let (open, what, related) = match its.filter(|_| named).unwrap_or(open) {
        let (outer, mut fixed) = (matches_sem::given::outside(ts, node, under)?, false);
        let (outside, within) = (std::cell::OnceCell::new(), std::cell::Cell::new(None));
        let (part, unnamed) = match read {
        let (pens, mut names) = self.settle(st, el);
        let (pens, mut names) = self.settle_at(st, el, &el.hover_place());
        let (pens, mut names) = self.settle_at(st, el, &place);
        let (pens, mut names) = self.settle_for(st, (el, seen), &place);
        let (place, mut asks) = (place.filter(|it| !it.written.tells_nothing()), false);
        let (place, of_the_group) = (self.place(), self.opened.clone());
        let (put, cap) = ((over, put), crate::report::PRINT_CAP);
        let (reach, depth, at) = self.kept.as_deref()?;
        let (reach, mut shown) = (cx.reach(), ShownMetas::default());
        let (said, _, _, whose) = self.said_and_whose(&e, place, Asker::NOBODY);
        let (said, beside, bound, whose) = self.said_and_whose(e, place, asker);
        let (said, could_unfold) = self.shut_among(cx, &self.sealed_met);
        let (scope, mut records) = (names.scope(), types_at_sight(&self.k, st, terms, depth));
        let (seen, most) = (self.seen, if self.for_a_print() { 256 } else { 64 });
        let (shown, metas) = self.shown(cx, st, ty, false);
        let (shown, metas, term) = self.shown_with_its_term(cx, st, v, false);
        let (shown, names, cut) = {
        let (sides, _) = self.shown_together_naming(cx, st, ty, sides, decided, capped, &[], &[]);
        let (sides, printed) = ([("searched", quoted)], [(t, names)]);
        let (Some((steps, first_lets)), false) = (live, early.is_empty()) else {
        let (stated, found, read) = self.shown_with_its_term(cx, st, &part, false);
        let (stated, remedy) = match self.seen.out_of_reach(&name) {
        let (t, written) = (self.as_shown(st, t), WrittenHere::default());
        let (term, depth) = (printed.term, printed.names.names.len() as u32);
        let (text, _) = texts.pop().expect("a text for the term");
        let (text, found, term) = self.shown_with_its_term(cx, st, v, decided);
        let (texts, _) = cx.show_terms_naming_as_far_as(st, self, &[*one, *other], &hyps, cap);
        let (texts, alone, stands, becomes, remedy): (&[TmRef], bool, &str, &str, &str) =
        let (texts, names) = cx.show_terms_naming(st, self, &[t], &[], false);
        let (true, Part::Term(shown)) = (self.seen.heads_are_wanted(), print) else {
        let (ts, (cap, by), display) = (self.terms(), self.hover_cap(), crate::report::PRINT_CAP);
        let (ts, by, depth) = (at.ts, (at.ts, at.stack), at.cx.lvl().0);
        let (ts, depth) = (self.seen.terms(), record.names.names.len() as u32);
        let (ts, depth) = (self.terms(), cx.lvl().0);
        let (ts, id) = (st.ts, |it| st.m.outer_id(it).1);
        let (ts, levels) = (at.ts, Vec::from_iter(all.filter(|_| over == at.cx.lvl().0)));
        let (ts, most) = (self.terms(), SHOWN_STEPS as usize);
        let (ts, mut assumed) = (self.terms(), Vec::new());
        let (ts, mut found) = (self.terms(), None);
        let (ts, mut out, mut work) = (self.terms(), Vec::new(), vec![self.seal(c).1]);
        let (ts, n) = (el.terms(), self.k.lvl().0);
        let (ts, n) = (self.terms(), cx.k.lvl().0);
        let (ts, name) = (st.ts, |it| st.ts.name(&st.m.text_of(it)));
        let (ts, ty) = (st.ts, st.peek(ty));
        let (types, spent_at) = (todo.clone(), st.steps() + SHOWN_STEPS);
        let (unfolds, assumed): (Vec<_>, Vec<_>) =
        let (ways, own) = self.seen.ways_to(item, name);
        let (whole, own_prefix) = (self.def_read(c)?.name, self.seen.prefix());
        let [(expected, mut metas), (actual, more)] = both;
        let [(one, _), (other, _)] = &shown.printed[..] else {
        let [first, second] = sides.map(|v| self.ready_to_show(cx, st, ty, v, decided, &written));
        let [mut one, mut other] = [texts.next()?, texts.next()?];
        let _of_it = el.seen.printing_a_goal(hole);
        let _printing = self.deciding(|| FailedTypes {
        let a_blank_brings_one = |lifts: &unfold::Lifts, level: u32| {
        let a_byte = SHOWN_STEPS / crate::report::SHOWN_CAP as u64;
        let a_field = |st: &mut Reader<'_, '_>, (of, k): (Option<RecordId>, usize), ty: Val| {
        let a_function = self.seen.for_a_refusal_alone(|seen| {
        let a_part = |st: &mut Reader<'_, '_>, ty: Val| {
        let a_pun = match self.toks.toks.get(..tok.ix()).unwrap_or_default() {
        let a_tree_is_too_large = read_as_a_graph.get() || {
        let actions = self.nested_actions(el);
        let added = crate::matter::Added::WhatNoTacticChooses {
        let after = first
        let after = self
        let alike = |both: [TmId; 2], around: u32| {
        let alike_by_a_fold = sides[0] == sides[1] && crate::report::marks_in(sides[0]).folded;
        let all = all.reduce(|a, b| ts.add(Tm::CofAnd(a, b)));
        let all = arguments.len();
        let all = cx
        let all = self
        let all = self.reach().writable_in(el.terms(), self.k.lvl().0);
        let all: Vec<&NotInScope> = (shown.not_in_scope.iter())
        let among = |names: &[std::sync::Arc<str>]| names.iter().any(|it| **it == *self.text(tok));
        let an_argument = |(at, brace): (usize, &str)| {
        let anew = goal.is_some() || lines.is_some() || !faces.is_empty();
        let answer = st.broken_off_at(began + left, |st| ask(st, &asked));
        let anything = anew || !wide.is_empty() || !wide_values.is_empty();
        let apart = Cx {
        let applies = |t: &TmId| {
        let arenas = (self.arenas.iter().chain(&self.where_arenas)).chain([&self.ast]);
        let arenas = std::iter::once(self.ast).chain(self.arenas.iter().copied());
        let arguments = std::cell::LazyCell::new(|| self.names_that_are_arguments());
        let around = (el.look_ups.reads_types_back.take()).then(|| {
        let around = (goals.iter())
        let around = read_again::Around {
        let around = |o: &&OpenedInAClause| {
        let as_a_term_states_it = || (self.said(&name).to_string(), self.said(&name).is_a_mark());
        let as_built = self.built(at, st).put((at.ts, at.stack), over, t);
        let as_it_is_shown = |e: &meta::MetaEntry, t: TmId| {
        let as_named = |t: TmId| {
        let as_recorded = |line: &Option<LineAnew>| {
        let as_written = self.head_to_write(left_out);
        let asked =
        let asked = (could_unfold.iter().filter_map(|d| self.def_read(*d)))
        let asked = [(self.k.lvl().0 as usize, t)];
        let asked = vec![error::Related::Abstract {
        let asked = WrittenHere::default();
        let asked = WrittenHere::of_a_goal(self.k.env());
        let asked: std::cell::RefCell<Map<Box<str>, bool>> = Default::default();
        let asked: Vec<(usize, TmId)> = (theirs.chain(own))
        let asked: Vec<(usize, TmId)> = terms.iter().map(|(k, t)| (depth + k, *t)).collect();
        let asked: Vec<_> = asked.filter(|it| !refusal.related.contains(it)).collect();
        let asks = |(one, _): &(WrittenFor, u32)| {
        let asks = || short.iter().filter(|it| it.told_computed).take(MOST);
        let assumed =
        let ast = arenas.find(|ast| ast.tree() == tree && ast.span(node).holds_in(self.src))?;
        let at = Asking {
        let at = e.term.and_then(|t| self.spans.get(&t).copied());
        let at = e.term.and_then(|t| self.spans.get(&t).copied());
        let at = match entries {
        let at = match written {
        let at = self.name_at(tok).span;
        let at = self.place_of_text(lines, legend.site);
        let at = self.span(e);
        let at = self.span(t);
        let at = |l: &Option<u32>| match *l {
        let At { span, about } = at;
        let At { span, about } = at;
        let At { span, about } = at;
        let At { span, about } = self.name_at(label);
        let at_its_place = |e: &meta::MetaEntry, t: TmId| -> Placed {
        let ats = Vec::from_iter(ats.into_iter().filter(inside));
        let back = |l| (all.iter().position(|it| *it == l)).expect("listed above") as u32;
        let bare = whole.rsplit('.').next().unwrap_or(whole);
        let bare = |at: &Span| {
        let bare_is_hidden = self.seen.short(whole).len() < whole.len()
        let barred = (self.seen.row_of_kernel(&[KernelRef::Sealed(d)]))
        let before = parent.map_or((0, true), |p| (p.binds, p.one_by_one));
        let before = scope.checkpoint();
        let before = self.metas.came_through.get();
        let before = self.scope.depth();
        let before = self.side_jobs.len();
        let before = self.src[..site.start as usize].chars().rev().take(unopened);
        let began = st.steps();
        let began = st.steps();
        let beginnings = (!capped).then_some(most);
        let behind = !named && refusal.kind == ElabErrorKind::RewriteNoOccurrence;
        let behind = || self.seen.definition_met(self.a_form(at, d)?.1.first()?);
        let beneath: Vec<_> = (binders[depth..].iter().enumerate())
        let beneath_the_place = |shown: &antt_terms::error::Shown| {
        let beside = shown.split_off(shown.len() - asker.beside.len());
        let binder = self.named_implicit(self.fits_in_other_brackets(label, binders)?);
        let binders = (!el.patterns.is_empty()).then(|| self.writable_in(terms));
        let blank = &*terms.name_str(kname) == "_";
        let blank = what.ends_with("`_`");
        let blank = || Line {
        let blanks = (out.iter_mut()).chain(under_goals.iter_mut().map(|(_, blank)| blank));
        let bound = (names.names[depth..].iter())
        let bound = caught(st, |st| {
        let bound = Cx {
        let bound = |text: &str| self.seen.means_something_of_the_declaration(&place, text);
        let bound = |text: &str| {
        let branch = e.theory.clone();
        let by = Rc::new(names);
        let by_a_let = |term| {
        let by_a_let = || (written.forms.get()?).one_named_in(ts, (cx.k.lvl().0, t));
        let by_its_call: Vec<bool> = (faces.iter())
        let by_name = std::cell::RefCell::new(Vec::new());
        let by_number = |name: &str| name[1..].bytes().all(|b| b.is_ascii_digit());
        let by_value = |st: &mut Reader<'_, '_>,
        let call = Some(st.through_solutions(ty)).filter(|it| it.glued)?;
        let cap = beginnings.or(capped.then_some(crate::report::PRINT_CAP));
        let cap = Some(crate::report::MATCHED_PRINT_CAP);
        let claimed = |name: &Name| self.display.claimed.iter().any(|it| it.name == *name);
        let closers = toks[after..].iter().filter(written).take(depth);
        let closers: Vec<_> = closers.take_while(|tok| tok.kind == RParen).collect();
        let constant = |node: &Node| match node {
        let context: Vec<Entry> = (order.iter())
        let contexts = root.postponed.of_jobs.take();
        let copied = |(names, records, telescopes, unwritable): Scope<'_>, t: TmId| {
        let copier = (pens.copier.showing_as_written(texts)).holding(held.into_iter().collect());
        let copier = (pens.copier.with_output_cap(crate::report::GOAL_PRINT_CAP))
        let copier = (seen.at_place(seen.copier(), place)).with_level_names(levels);
        let copier = (self.seen.at_place(self.seen.copier(), &place)).with_level_names(levels);
        let copier = copier.naming_local_functions(names_them.then(|| {
        let cost = st.steps() - began + (looked_at + nodes) as u64;
        let counts =
        let covered_by = |e: &meta::MetaEntry| {
        let cut = is_cut(&long).then_some(by);
        let cut = |text: &Part| text.print().ends_with(antt_text::print::CUT_MARKER);
        let cut = |text: &Part| text.print().ends_with(antt_text::print::CUT_MARKER);
        let cx = &self.context;
        let cx = Cx {
        let d = match at_sight(st, ty) {
        let d = Rc::make_mut(&mut cx.display);
        let d = st.in_a_share(|st| st.stuck_on(self.metas.natives(), v))??;
        let data = DataId(st.m.outer_id(d.0).1);
        let decided_by = |m, mentioned| {
        let decided_in =
        let decl_levels = u32::try_from(level_names.len()).expect("level parameter count fits u32");
        let definitions = (lets.as_ref())
        let definitions = unwritten.then(|| made.reach.definitions(depth));
        let depth = cx.k.lvl().0 as usize;
        let depth = deeper
        let depth = k.lvl().0;
        let depth = k.lvl().0;
        let depth = record.names.names.len() as u32;
        let depth = self.k.lvl().0 as usize;
        let depth = self.k.lvl().0;
        let depth = self.k.lvl().0;
        let depth = self.lvl().0;
        let depth = self.scope.depth();
        let depths = brief.chars().scan(0, |depth, c| {
        let directory = self.seen.directory();
        let done = caught(st, |st| {
        let earlier = is.names_end_at(at).map(|name| read.below(at.ts, name));
        let early = std::mem::take(&mut self.printed_early);
        let edit = (!named && !blank).then(|| match open {
        let edit = if o.written_as_a_blank {
        let edit = match root {
        let elaborated = AsElaborated {
        let elaborated = std::cell::OnceCell::new();
        let empty = "the empty system `[ ]` stands for it";
        let end = is.names_end_at(at).unwrap_or(depth);
        let end = match at.placed() {
        let ends_name = |rest: &str, by_number: bool| {
        let entries = &self.noted(at, st).entries;
        let entries = std::cell::LazyCell::new(|| self.as_elaborated());
        let error::Related::Introduced { at, .. } = &related else {
        let extra: Vec<(TmId, u32)> = [&assumed[..], &lets_read[..]].concat();
        let face_shown = |face: &FaceTerms| {
        let faces = &faces[..];
        let faces = cx.assumed.iter().rev();
        let faces: Vec<(TmId, TmId)> = (faces.iter().zip(&by_its_call))
        let faces: Vec<FaceTerms> = (record.faces.iter())
        let few = levels.iter().skip(levels.len().saturating_sub(few));
        let fields = tele.labels(st).into_iter().map(label).collect();
        let finding = crate::matter::type_mismatch::Finding::InOtherBrackets { binder, binds };
        let first = (self.named_to_unfold.iter().rev()).map(|(its, named, at)| (*its, (named, at)));
        let first = match written {
        let first = toks.partition_point(|tok| tok.span.start < sp.start);
        let first: Map<_, _> = first.collect();
        let fit = a_hover_names(names, display, below);
        let fit = |l| writable[l as usize].is_some() && !self.display.matched.has(Lvl(l));
        let for_a_note = std::cell::Cell::new(false);
        let form = (shown.form.as_deref().cloned())
        let found = (terms
        let found = binders.clone().find(|b| self.fits(other, b))?;
        let found = look(&self.metas, self.terms());
        let found = self
        let found = st.quote_folded(q, (ty, value), None, Some(Variables::ByPlaces(&places)));
        let free = ways.into_iter().find(|way| {
        let from = toks.partition_point(|tok| tok.span.start < at.start);
        let full = scope.depth();
        let full_terms = |lines: &[Line]| -> Vec<TmId> {
        let functions: Vec<_> = functions.collect();
        let goal = goal.map(|_| Shown::text(printed.next().expect("the goal")));
        let goal = record.goal.filter(|_| anew.goal.is_none());
        let goal: Option<TmId> = goal_tm.map(|t| legible(self, st, t));
        let goal_shown = goal;
        let goal_tm: Option<TmId> = match goal.map(|v| (v, shown(self, st, v, n))) {
        let goals = root.postponed.goals.take();
        let goes = self.held.drain(stays..).next().filter(|it| it.1 <= keep);
        let granted = || {
        let graphs_steps = std::cell::Cell::new(SHOWN_STEPS);
        let guests: Map<_, _> = (arenas
        let head = st.spine(call.v).head;
        let head = ts.add(reference(st, head)?);
        let head = |mut t: TmId| {
        let head_named = |declared: &str| match self.head_in_the_text(o) {
        let heads = self.noted(at, st).heads.as_ref();
        let held = (of.and_then(|ty| type_at_sight(st, *ty))).map(|against| {
        let held = held.unwrap_or_else(|| unfold::HeldByLets::at(cx, self));
        let held = |types: Vec<TmId>| {
        let held = || unfold::HeldByLets::within(el, reach, *depth, at).that_are_stuck();
        let helpers = std::cell::OnceCell::new();
        let here = el.brought_here();
        let here = self.brought_here();
        let here = self.lvl();
        let here = self.lvl();
        let here = self.place(el);
        let here: Vec<Lvl> = (functions.filter(|f| is_a_variable_of(f, st, cx)))
        let hidden = (name.split_once('.'))
        let hidden = |k| declared.is_some_and(|id| self.field_is_hidden(id, k));
        let higher = decl.cons.iter().any(|c| c.dims != 0);
        let hint = terms.name_str(written.unwrap_or(kname));
        let holds = |d: &DefId| cx.k.theory().holds(*d);
        let holds = |d: &DefId| cx.k.theory().holds(*d);
        let holds = |print: &std::sync::Arc<antt_text::show::Term>| {
        let holds = |s| at.holds(s);
        let holds = |s| at.holds(s);
        let holds = |s| cx.k.theory().holds(s);
        let holds_a_metavariable = meta::a_metavariable_in(self.terms(), t).is_some();
        let holds_one = |t: TmId| {
        let holed = match self.seen.something_stands_by_its_signature() {
        let hyps: Vec<Lvl> = (cx.unnamed_hyp_levels().into_iter()).collect();
        let hyps: Vec<Lvl> = (cx.unnamed_hyp_levels().into_iter()).collect();
        let i = self.kernel_ix(ix)?;
        let id = self.binder_id(tok);
        let id = self.terms().add(tm);
        let if_closed = |ty: TmId| {
        let in_a_face = matches!(written, Written::TubeInAFace(..));
        let in_a_match = matches!(bound_in, BoundIn::AMatch);
        let in_a_print = self.for_a_print() && self.seen.computed_types();
        let in_a_text = at.holds_in(self.src) && !at.text(self.src).trim().is_empty();
        let in_a_text = at.holds_in(self.src) && !at.text(self.src).trim().is_empty();
        let in_brackets = |name: String| match self.seen.names_a_part_at(&self.place(), &name) {
        let in_force = (here.opened.iter().filter(|o| !o.labels.is_empty())).filter(|o| {
        let in_hand = self.functions_in_hand_now_or_before();
        let in_hand = self.functions_in_hand_now_or_before();
        let in_its_term = (asker.beside.iter().find(|(k, _)| *k == of_the_asker))
        let in_scope: Vec<bool> = lines.iter().map(|l| l.shown && !l.anon).collect();
        let in_words =
        let InARecord::ValueOf(name) = self else {
        let index = antt_terms::syntax::Ix(self.lvl().0 - 1 - name.0);
        let index = self.k.lvl().0.checked_sub(1 + level)?;
        let info = Info {
        let inside =
        let instances = el.instance_variables(self);
        let instead = "write `[ ]` instead (in parentheses where it is an argument)";
        let is_a_function_in_hand = |l: u32| {
        let is_a_let: Vec<bool> = (0..n).map(|l| values.contains_key(&l)).collect();
        let is_a_name = |at: &At| match at.about {
        let is_cut = |it: &(String, _, _)| it.0.ends_with(antt_text::print::CUT_MARKER);
        let is_dim: Vec<bool> = kinds.iter().map(|k| *k == LevelKind::Dim).collect();
        let is_hidden = |scope: &crate::live_scope::LiveScope<'_>, l: usize| {
        let is_in_both = |shared: u32| self.noted_in.has_the_binder_of(st, cx, shared);
        let is_long = |a: &str, b: &str| a.len().max(b.len()) > crate::report::PRINT_CAP;
        let is_told = |l: u32| {
        let it = last.take().filter(same).unwrap_or_else(new);
        let item = match item {
        let its = refusal.undetermined().map(meta::Undetermined::Meta);
        let job = self.job_to_show_computed(cx, st, Span::default(), &printed, true);
        let kept = (self.k.clone(), self.lets_among_the_opened(&spec));
        let kept = el.names_of_prints.take().filter(same).map(|it| it.2);
        let kept = self.metas.decided_placeholders();
        let kept = |name: &str, made: bool| {
        let kind = |k: usize| match asker.bound.get(k) {
        let kname = kname.unwrap_or_else(|| cx.k.lookup(st, n - 1 - lvl).expect("in range").name);
        let known = std::cell::RefCell::new(crate::hash::Map::<DefId, bool>::default());
        let label = |it| self.label_named(&self.terms().name_str(it));
        let last =
        let last_place: std::cell::RefCell<Option<(*const meta::MetaEntry, Option<AtThePlace>)>> =
        let later = std::mem::replace(&mut self.not_in_scope, first);
        let left = (self.seen.max_steps() / 16).checked_sub(self.hovers_asked_for.get())?;
        let left = 8 * size as u64 + LINE_GRANTS[1];
        let left_out = |l: u32| record.names.unwritable.get(l as usize) == Some(&true);
        let legend = self.level_legend(p);
        let legend = self.level_legend(p);
        let legible = |this: &Self, st: &mut Reader<'_, '_>, t: TmId| {
        let legible_as = |this: &Self, st: &mut Reader<'_, '_>, t: TmId, is: InARecord| {
        let lets = (0..n).filter(|l| elaborated[*l as usize].definition.is_some());
        let lets = (all[levels.len()..].iter().map(name)).collect::<Option<_>>()?;
        let lets = (lets.table()).map(|lets| LetsHere { lets, fit: &fit });
        let lets = self.lets_among_the_opened(&spec);
        let lets = self.lets_to_show(st, &writable, true);
        let lets_read: Vec<(TmId, u32)> = (values.iter())
        let levels = el.metas.level_names(&el.level_names);
        let levels = el.metas.level_names(&el.level_names);
        let levels = self.metas.level_names(&self.level_names);
        let levels = self.metas.level_names_as_solved(&self.level_names);
        let levels = |n| ts.level_args(&vec![ts.level(KLevel::constant(0)); n]);
        let levels_now = |ls: &[&antt_terms::level::Level; 2]| {
        let library = module.split('.').next().unwrap_or(module);
        let lifted = |lifts: &unfold::Lifts| lifts.named_in(el.terms(), &[put]);
        let limit = e.limit.map(error::Limit::of);
        let lin = self.step(LinEv::Bind { lvl, name, surface });
        let line = whole[..end].lines().next().unwrap_or("");
        let lines = (!at_a_limit && !unlisted && !anew.iter().all(as_recorded))
        let lines = self.toks.lines(self.src);
        let lines = self.toks.lines(self.src);
        let lines = std::cell::OnceCell::new();
        let lines = || lines.get_or_init(|| self.toks.lines(self.src));
        let list = asked.so_far();
        let lists = |leaf: &WrittenAtALeaf| leaf.wholes.borrow().iter().any(|w| w.0.0 == name);
        let live = (self.live_names.take()).and_then(|(names, lets)| Some((names.steps?, lets)));
        let long = if cap == display {
        let longs = long.len();
        let looked_at = written.calls.borrow().len().min(MOST_PAIRS_LOOKED_AT);
        let lost = self.through_lost.get();
        let lost = |steps: u64| {
        let lvl = self.k.lvl();
        let lvl = self.k.lvl();
        let lvl = self.k.lvl();
        let made = (self.scope.checkpoint(), self.checkpoints);
        let marked = marks.put(
        let marks = || self.toks.layout_on_one_line(at);
        let may = Box::new(crate::message::MayDo {
        let may_be_solved = (full_terms(&lines).into_iter())
        let members = || {
        let mentioned = unnamed_mentioned(scope, el.terms(), terms, depth);
        let mentioned: Vec<usize> = (0..n as usize)
        let message = &refusal.message;
        let metas = &self.metas;
        let module = &*self.seen.by_the_mounts(module);
        let module = self.seen.module_of(whole);
        let module = whole.and_then(|whole| self.seen.module_of(whole));
        let module = whole.strip_suffix(declared_as)?.trim_end_matches('.');
        let module = |it: String| {
        let more = (more.into_iter())
        let more = named.len() as u32;
        let more = self.whose(&rest);
        let more: Vec<NotInScope> = more.iter().filter(told).cloned().collect();
        let more: Vec<Option<TmId>> = (more.iter())
        let most = el.beginnings.get().unwrap_or(crate::report::TERM_CAP);
        let moved = ts.rebuild_free_vars::<()>(marked, &mut |ts, _, i, bound| {
        let moved = |t: TmId, [from, to]: [u32; 2], level: &dyn Fn(u32) -> u32| {
        let mut all = levels.to_vec();
        let mut along = |st: &mut Reader<'_, '_>, head: (TmId, Val), labels: &[String]| {
        let mut anew: Vec<Option<LineAnew>> = vec![None; record.lines.len()];
        let mut arenas = std::iter::once(self.ast).chain(self.arenas.iter().copied());
        let mut assumed = self.assumed.clone();
        let mut at = self.lin.as_deref();
        let mut barred: std::collections::BTreeMap<String, Vec<(String, NamedItem)>> =
        let mut base: Option<usize> = None;
        let mut beneath = env;
        let mut binders: Vec<Name> = (0..depth as u32)
        let mut body = el.seen.def_body_read(d)?.term()?;
        let mut body = metas.entry(m).solution()?;
        let mut both = self.shown_together(cx, st, None, [expected, actual], decided, true);
        let mut boundary: Vec<Face> = Vec::new();
        let mut brief: String = (line[..taken].chars().filter(|c| !c.is_control())).collect();
        let mut by_a_path = |whole: &str| match self.seen.out_of_reach(whole) {
        let mut by_level: Map<u32, Entry> = shown.zip(context).collect();
        let mut cases: Map<_, Set<_>> = Map::default();
        let mut cofibration = None;
        let mut context = Vec::new();
        let mut could_unfold = Vec::new();
        let mut cur = cx.lin.clone();
        let mut cx = Cx::new(KCxt::empty());
        let mut cx = self.clone();
        let mut d = Display::clone(&self.display);
        let mut d = Display::clone(&self.display);
        let mut d = Display::clone(&self.display);
        let mut d = Display::clone(&self.display);
        let mut d = Display::clone(&self.display);
        let mut d = Display::clone(&self.display);
        let mut decided: Vec<Decided> = Vec::new();
        let mut definitions: Option<Vec<AsElaborated>> = None;
        let mut depth = self.noted_in.lvl().0;
        let mut display = Display::clone(&self.display);
        let mut end = whole.len().min(240);
        let mut entries = vec![(None, None); depth as usize];
        let mut failed = std::mem::take(&mut self.woken_failures);
        let mut fields = Vec::new();
        let mut fields: Vec<(usize, Vec<Name>, Vec<ImplicitBinder>, TmId)> = Vec::new();
        let mut first_of_its_clause: Map<Span, Span> = Map::default();
        let mut found = ShownMetas::default();
        let mut found = ShownMetas::default();
        let mut fresh: Vec<u32> = Vec::new();
        let mut heads: Vec<(&crate::scope::OpenedFrom, Option<(TmId, Val)>)> = Vec::new();
        let mut held: Vec<antt_text::copy::Held> = (lines.iter())
        let mut hidden = hidden.into_iter().peekable();
        let mut holed: Vec<(String, crate::matter::NamedItem)> = Vec::new();
        let mut hovers = root.postponed.hovers_to_compute.take().0;
        let mut job = self.job_to_show_computed(cx, st, at, &printed, false);
        let mut jobs = std::mem::take(&mut self.nf_jobs);
        let mut jobs = std::mem::take(&mut self.nf_jobs);
        let mut jobs = std::mem::take(&mut self.side_jobs);
        let mut jobs = Vec::new();
        let mut keep = base.map_or(0, |i| i + 1);
        let mut kept = blanks_bound_once::Kept::over(self.seen.terms());
        let mut kept = self.prints_for_a_host.borrow_mut();
        let mut kinds = Vec::from_iter((0..n).rev().map(|i| kind_of(st, self.k.value(st, i))));
        let mut known: crate::hash::Map<TmId, (Option<RecordId>, Vec<FieldAt>)> =
        let mut last = self.brought_last.borrow_mut();
        let mut lets = meta::LiveLets::sharing(&root.postponed.readings);
        let mut lets = self.written_lets_named_by(ts, goal, n, read);
        let mut level_places = Vec::new();
        let mut levels = Vec::from_iter(slots.filter(|it| it.1 == blank).map(|it| it.0.0));
        let mut line_of: Vec<Option<usize>> = vec![None; depth as usize];
        let mut lines: Vec<Line> = Vec::with_capacity(n as usize);
        let mut listed: Vec<bool> = (lines.iter())
        let mut live = self.live_names.take().unwrap_or_else(|| {
        let mut made: Map<(Val, usize), usize> = Map::default();
        let mut marks = self.toks.layout_on_one_line(whole).into_iter().peekable();
        let mut marks = WrittenNow::over(depth + 2 * n);
        let mut mentioned = vec![false; n as usize];
        let mut met = self.shut_in_terms(at, terms, |d| self.sealed_met.contains(&d));
        let mut met = Vec::new();
        let mut met: Vec<DefId> = also.to_vec();
        let mut named = parts.put((ts, stack), depth, there);
        let mut named = Vec::new();
        let mut named = Vec::new();
        let mut named = Vec::new();
        let mut names = ContextNames::of(scope, depth + beneath.len());
        let mut names = ContextNames::of(scope, n as usize);
        let mut names = kept.unwrap_or_else(|| {
        let mut names = LiveNames::new(
        let mut names = record.names;
        let mut next = self.outer.take();
        let mut next = self.outer.take();
        let mut nodes = 0;
        let mut note = |t: TmId, d: u32, fresh: &mut Vec<u32>| {
        let mut noted = self.nf_jobs.iter().filter_map(|job| job.asked.as_ref());
        let mut noted: Option<DecidingGuard> = None;
        let mut now = vec![(None, None); record.lines.len()];
        let mut open = ShownMetas::default();
        let mut open: Vec<bool> = printed.iter().map(open).collect();
        let mut opened: Map<u32, (TmId, u32)> = (self.nearest(MOST_PAIRS_LOOKED_AT))
        let mut out = metas.unsolved(
        let mut out = String::new();
        let mut out = vec![None; self.k.lvl().0 as usize];
        let mut parents: Vec<usize> = Vec::new();
        let mut passed_on_by = None;
        let mut path: Vec<Rc<Lin>> = Vec::new();
        let mut pens = self.pens_for(st, (el, el.seen), &el.place());
        let mut places = root.postponed.hovers.take();
        let mut places = Vec::new();
        let mut places = Vec::new();
        let mut printed = scope
        let mut projected: crate::hash::Map<(TmId, Name), TmId> = Default::default();
        let mut read_before: Map<_, _> = Map::default();
        let mut ready = [first.map(|(t, found)| (as_named(t), found)), second];
        let mut records: Vec<(u32, (String, String), u32)> = Vec::new();
        let mut records: Vec<crate::report::RecordInScope> = (records.into_iter())
        let mut related: Vec<error::Related> = Vec::new();
        let mut reqs: Vec<(usize, TmId)> = Vec::new();
        let mut root = own;
        let mut root = own;
        let mut said = crate::message::Parts::default();
        let mut said = error::Legend::of(said, Vec::new());
        let mut shown = None;
        let mut shown = shown.into_iter();
        let mut shown = ShownMetas::default();
        let mut shut: Vec<(String, Shut)> = Vec::new();
        let mut spare: Vec<bool> = (written_let.iter().zip(self.as_elaborated()))
        let mut spec = self.job_with_no_types(st, el, goal, names, wide, lets)?;
        let mut stand = Vec::from_iter(goal.filter(applies).map(|t| (None, t)));
        let mut steps = std::iter::successors(self.lin.as_deref(), |step| step.parent.as_deref());
        let mut terms: Vec<(TmId, u32)> = (goal.or(record.goal).map(|t| (t, depth)).into_iter())
        let mut texts = texts.into_iter().map(|(text, _)| text);
        let mut texts = texts.into_iter();
        let mut there = (toks[from..].iter()).take_while(|tok| tok.span.start == at.start);
        let mut to_list: Vec<usize> = (0..record.lines.len())
        let mut todo = functions;
        let mut todo: Vec<_> = wanted(st, *ty).into_iter().flatten().collect();
        let mut todo: Vec<TmId> = (goal_tm.into_iter())
        let mut told = told.into_iter();
        let mut told: Set<_> = Set::default();
        let mut told: Vec<(ElabError, Option<Later>)> = Vec::new();
        let mut under_goals = Vec::new();
        let mut values: std::collections::BTreeMap<u32, Option<TmId>> = Default::default();
        let mut values_shown: Vec<FaceTerms> = Vec::new();
        let mut variables = Vec::new();
        let mut waiting = Vec::with_capacity(rows.len());
        let mut who = |m: antt_terms::syntax::MetaId| {
        let mut with_a_line = Vec::new();
        let mut within = |cap, it| {
        let mut words: Vec<(&str, bool)> = Vec::new();
        let mut written_let: Vec<Option<TmId>> = vec![None; n as usize];
        let n = cx.k.lvl().0 as usize;
        let n = cx.k.lvl().0;
        let n = pairs.len() as u32;
        let n = self.k.lvl().0;
        let n = self.k.lvl().0;
        let n = self.k.lvl().0;
        let n = self.k.lvl().0;
        let name = &*self.seen.by_the_mounts(name);
        let name = self.name_as_written_in(ast, node)?;
        let name = self.name_in_the_text(node)?;
        let name = self.text(tok);
        let name = self.text(tok);
        let name = self.text(tok);
        let name = |l: &u32| Some(writable[*l as usize]?.0);
        let name_of = |m: &antt_terms::syntax::MetaId| {
        let named = (lets, &names.scope, &*cx.display, below);
        let named = (lets.iter().map(|it| it.1))
        let named: std::collections::BTreeMap<u32, TmId> = specs
        let named_in = |st: &mut Reader<'_, '_>, t: TmId, below: u32| match &definitions {
        let names = &*by;
        let names = guest.names.iter();
        let names = self.writable_in(st.ts);
        let names: Vec<String> = parts
        let names_a_let = !(cx.written_lets_named_by(self.terms(), t, cx.lvl().0, &[])).is_empty();
        let names_a_let = |(t, _): &(TmId, _)| {
        let names_at_the_place = |root: &meta::MetaEntry| -> Option<AtThePlace> {
        let names_them = !(el.where_names.is_empty() || place.untried);
        let naming = |st: &mut Reader<'_, '_>, v, below: u32, steps: u64| {
        let native = barred && crate::report::may_be_a_native_operation(&name);
        let new = || BroughtHere {
        let newly: Vec<Lvl> = hidden.filter(|l| d.hidden.add(*l)).collect();
        let no_last_word = |&(id, _): &(meta::ConstraintId, unify::UnifyError)| {
        let node = match origin {
        let node = self.metas.level_origin(p).item.and_then(|item| item.node);
        let nodes: usize = list.pairs.iter().map(|pair| pair.size).sum();
        let none = texts.is_empty();
        let note = match bound_in {
        let noted = last.filter(|step| step.determined.get());
        let noted = sink.map(|_| question().into());
        let noted = WrittenFor {
        let noted: Option<Vec<_>> = levels.iter().map(at).collect();
        let nothing = hidden.peek().is_none();
        let number = (self.lin.as_ref()).map_or(0, |last| Rc::as_ptr(last) as usize);
        let o = self.metas.level_origin(p);
        let obligation = |(scope, records, telescopes, written): Scope<'_>,
        let occurs = |name: &str, by_number: bool| {
        let of = (self.seen, &self.metas);
        let of = Named::Item(of);
        let of = self.origin_as_data(&self.metas.entry(m).origin);
        let of = |ast: &'_ crate::ast::Ast| {
        let of = |k: usize| {
        let of @ KernelRef::Field(_) = self.seen.row(field).kernel else {
        let of_a_boundary = std::cell::RefCell::new(None);
        let of_a_goal = || WrittenHere::of_a_goal(self.k.env());
        let of_a_guess = |origin: &meta::Origin| {
        let of_a_module = |(module, mut names): (String, Vec<(String, NamedItem)>)| {
        let of_holes = self.of_holes_as_told.clone();
        let of_levels = antt_text::print::Names::of_levels(&levels);
        let of_records: Vec<(Name, TmId)> = (records.iter().enumerate())
        let of_the_blocks: u32 = here.blocks.blocks.iter().map(|b| b.2).sum();
        let of_the_sides = ready.iter().filter_map(printed_of).count();
        let on = self.metas.waits_on(m);
        let on_one_line = || crate::session::one_line(self.src, &[], &marks(), at);
        let on_one_line = || {
        let one = |(l, field): (Lvl, Option<Name>)| (l, field, nameable && field.is_some());
        let one = |(tok, lvl, skeleton, its, told): &OpaqueFn| {
        let one = |(tok, lvl, skeleton, its, told): &OpaqueFn| {
        let open =
        let open =
        let open = (goal_shown.into_iter())
        let opened = self.amb.opened_in_a_guest.clone();
        let opened: Vec<Entry> = (opened.iter())
        let openers = toks[..first]
        let openers: Vec<_> = openers.take_while(|tok| tok.kind == LParen).collect();
        let opens = |c| c == '{' || c == '⦃' && matches!(self.gathers, Gather::Types(_));
        let operations: Vec<String> = (native.iter())
        let or_so_far = |read: Result<TmId, TmId>| read.map_err(|cut| so_far.set(Some(cut))).ok();
        let order = each_behind_what_it_names(terms, n, |l, moves| {
        let origin = (scope.checkpoint(), 0);
        let other = ArgLabel {
        let outer = match self.written.noted.borrow().is_empty() {
        let outer = self.written.hypotheses.take();
        let over = blanks_bound_once::Context {
        let over = self.k.lvl().0;
        let over_all = |(l, ty): (u32, TmId)| {
        let own =
        let own = &self.metas.entry(m).origin;
        let own = &self.metas.entry(m).origin;
        let own = &self.metas.entry(m).origin;
        let own = asker.beside.iter().copied();
        let own = self.seen.in_its_block(name);
        let own = || {
        let pairs: Vec<(WrittenPair, Val)> = (self.by_place(at, st, env).iter().copied())
        let parent = self.lin.as_deref();
        let part = mentioned && own.describe() != root.describe();
        let part = part.plain();
        let part = |t, more| text(st, (t, bound + more), of, room);
        let part = |v| value(st, v, room).unwrap_or_else(|| ts.add(Tm::Prf));
        let parts = (message.found().iter()).chain(message.advice().unwrap_or_default());
        let parts = std::cell::RefCell::new(Vec::new());
        let passed = match head {
        let passes = |call: TmId| {
        let pens = match cap {
        let pens = match cap {
        let pens = match cap {
        let pens = Pens {
        let pens = pens.with_output_cap(antt_text::print::SHOWN_BYTES);
        let pens = pens.with_output_cap(cap);
        let pens = self.pens_for(st, (el, el.seen), &el.place());
        let pens = self.pens_for(st, (el, el.seen), place);
        let pens = self.pens_for(st, (el, seen), place);
        let place = error::Related::Introduced {
        let place = error::Related::Introduced {
        let place = Place {
        let place = Place {
        let place = self.hover_place();
        let place = self.place();
        let place = self.shown_there(cx, st, e, asker).map(|there| (cx, there));
        let place_of = |c: &unify::Constraint| {
        let places = ByPlaces {
        let places: Set<Span> = (guessed.iter())
        let plain = if blank { terms.name("x") } else { kname };
        let print = (term.filter(|_| kept).zip(metas.names)).map(|(term, by)| Printed {
        let print = Printed {
        let printed =
        let printed = Printed {
        let printed = Printed {
        let printed: Vec<TmId> = shown.printed.iter().map(|(t, _)| *t).collect();
        let printed_all = || (parts.take(), of_a_boundary.take());
        let printed_of = |side: &Result<(TmId, ShownMetas), (Part, Option<TmId>)>| match side {
        let printer = (el.seen.printer().with_level_names(levels.clone()))
        let printer = (pens.copier.with_output_cap(crate::report::GOAL_PRINT_CAP))
        let printer = (self.seen.printer().with_level_names(levels.clone()))
        let printer = printer.holding(held);
        let printer = || printer().unwrap_or_else(|| outside.get_or_init(|| printer_at(&place)));
        let printer = || {
        let printer_at = |place: &Place| {
        let proper = !blank && !cx.is_definition(st, lvl);
        let put = earlier.as_ref().unwrap_or(read).put(by, over, t);
        let put = place.filter(|_| asks).and_then(|place| {
        let put = self.asking(el, is_tidied, put);
        let put = ts.rebuild_free_vars::<()>(found, &mut |ts, _, i, bound| {
        let put = |el: &Self,
        let q = Q::new(depth + 2 * n).until(began.saturating_add(left));
        let quoted = text.print().into_text();
        let quoted_part = |scope: Scope<'_>, t: TmId, full: bool| -> Part {
        let reach = cx.reach();
        let read = fixed.then(|| k.eval(st, outer));
        let read = names_a_let.then(|| read_back_to_show_in(&cx.k, st, None, v, &[]));
        let read = read.and_then(|v| read_back_to_show_in(k, st, None, v, &[]));
        let read = read_back_a_graph_to_show(k, st, ty, &[], (Some(&through), lets), granted);
        let read = |d| (self.def_read(d)).is_some_and(|it| crate::report::omega_reads(it.name));
        let read = |this: &Self, st: &mut Reader<'_, '_>, lvl: u32, line: &mut Line| {
        let read_again = (0..metas.len() as u32)
        let read_as_a_graph = std::cell::Cell::new(false);
        let read_back =
        let reader = around.flatten().map(|around| {
        let readings = read_again::Shared::default();
        let ready = (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t);
        let ready = cx.put_as_far_as_read(self, st, asked, ready);
        let record = Some(RecordTerms {
        let refusal = ElabError::depends_on(span, name, msg).came_out_of(self.ast.tree());
        let refusal = self.whose(&metas).finds(at, |reason| {
        let refusal = |mentions| {
        let refused = error::refused_by_the_kernel((e.kind, limit), said);
        let refused = met.iter().any(|d| self.seen.stands_in_refused(*d));
        let related = (all.iter())
        let remedy = match barred {
        let remedy = match barred {
        let rest = {
        let rest: Vec<NotInScope> = (self.not_in_scope.iter())
        let root = whole(m);
        let row = directory.global_of_sort(sort)?;
        let rows = self.metas.stand_ins(!self.goals.is_empty());
        let run = (unnamed_hyps.into_iter())
        let said = Clause::DoNotUnfold {
        let said = Clause::WaitsOn {
        let said = Clause::WhatIsShown {
        let said = crate::m![
        let said = crate::m![error::beneath_unwritten(&beneath, &mut places), said];
        let said = crate::matter::reason::Clause::AbbreviationWithALine {
        let said = crate::matter::reason::Clause::StandBySignature {
        let said = match found {
        let said = said.unwrap_or_else(|| self.said_of(KernelRef::Con(c), whole));
        let said = self.said_in(cx, whole);
        let said = self.said_of(head.kernel, whole);
        let said = self.stated(cx, whole);
        let said = Some(self.stated(cx, whole)).filter(|said| !said.is_a_mark());
        let said = vec![self.of_a_form(cx, by, form)];
        let said = what_it_quotes(refusal);
        let same = |it: &(seen::Seen<'a>, BroughtHere, _)| {
        let same = |it: &BroughtHere| {
        let scope = names.scope();
        let scope = names.scope();
        let scope = self.scope.as_mut().expect("the first step begins a scope");
        let scope = Self::scope_under(&level_names, seen, here);
        let seen = el.seen.by_the_header_alone();
        let seen = self.seen;
        let settled = self.seen.lines_settled();
        let shared = read_again::Shared::default();
        let shared = shared_parts::bound_once(self.seen, t).map(|t| within(cap, t));
        let short = within(display, t);
        let shown = (0..n).filter(|l| lines[*l as usize].shown);
        let shown = crate::matter::reason::LevelShown {
        let shown = scope.show_prefixes_beneath(
        let shown = self.read_back_the_arrows(&cx.k, st, pieces, named);
        let shown = show(scope, mentioned);
        let shown = shown.map(|t| {
        let shown = ts.rebuild_free_vars::<()>(definition, &mut |ts, _, i, bound| {
        let shown = {
        let shown = |f: &&FunctionInHand| names.written.get(f.0.0 as usize) == Some(&true);
        let shown = |this: &Self, st: &mut Reader<'_, '_>, v: Val, below: u32| {
        let shown_as = self.shown_as.clone();
        let shown_level = |l: &antt_terms::level::Level| {
        let ShownThere {
        let side = NfSide {
        let sides = (self.side_jobs.iter_mut()).filter_map(|job| job.side.as_mut());
        let sides = ready.map(|side| match side {
        let sides = |el: &Self,
        let sides: Vec<String> = (own().filter(|side| !side.only_long))
        let sink = (self.deciding.as_ref()).filter(|_| !self.a_refusal_is_noted());
        let sites: Set<(Span, String)> = (guessed.iter())
        let size = termmap::size_at_most(ts, t, SHOWN_STEPS as usize)?;
        let size = || (self.metas).zonked_size_within(ts, &mut Map::new(), t, most);
        let slots = self.surface.numbered().into_iter().filter_map(|it| it.2);
        let small = |t| termmap::size_at_most(self.terms(), t, SHOWN_STEPS as usize).is_some();
        let so_far: std::cell::Cell<Option<TmId>> = Default::default();
        let solved = (solved_to.as_ref())
        let solved = self.metas.level_solution(p).map(|_| {
        let solved = solved.unwrap_or_default();
        let solved_to = self.metas.level_solution(p).map(|_| {
        let some = std::cell::Cell::new(false);
        let Some((&(start, end), (cx, ty))) = around else {
        let Some((by, form)) = found.and_then(|(by, d)| Some((by, self.a_form(lets.branch(), d)?)))
        let Some((cx, shown_there)) = place else {
        let Some((d, name)) =
        let Some((place, written)) = self.places_of_goals.get(&job) else {
        let Some((sink, noted)) = sink.zip(noted) else {
        let Some([mut served, _]) = self.as_built else {
        let Some(asked) = (self.seen.normal_form_of()).filter(|_| self.recording()) else {
        let Some(data) = self.data_read(sort.data) else {
        let Some(decl) = self.data_read(s.data) else {
        let Some(field) = self.seen.field_row(record, k as u32) else {
        let Some(granted) = self.through_grant().map(|granted| granted.min(steps)) else {
        let Some(left) = room.get().checked_sub(1) else {
        let Some(place) = place else { return t };
        let Some(rank) = asked.rank(span) else {
        let sp = self.ast.with_its_blocks(t);
        let spec = match view_unless_defined(st, ty) {
        let spec = self.job_with_no_types(st, el, goal, names, wide, lets)?;
        let specs = (self.side_jobs.iter())
        let spelled = crate::names::shown(bare).into_owned();
        let spelled = crate::names::shown(bare).into_owned();
        let spent_at = st.steps() + SHOWN_STEPS;
        let stale = |m: antt_terms::syntax::MetaId| {
        let stands_for_a_function = |l: u32| el.amb.opaque_fns.iter().any(|f| f.1.0 == l);
        let stays = (self.held.iter().zip(cx.display.no_entry.iter()))
        let stays = matches!(
        let steps = self.hover_steps();
        let stuck_on = match self.seeks {
        let surface = self
        let surface = self.surface.cons(id, Some((lvl, name, None)));
        let surface = self.surface.cons(id, Some((lvl, name, None)));
        let surface = self.surface.cons(id, Some((lvl, written, None)));
        let symbol = |s| Some(self.def_read(s)?.name.clone());
        let t = (cx.written_out_or_naming_lets(st, self, ty, *v))
        let t = (self.lvl().0, tidy::tidy(el, &self.k, st, t));
        let t = (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t);
        let t = cx.put(self, st, &written, false, (cx.k.lvl().0, t));
        let t = cx.put(self, st, written, true, (cx.k.lvl().0, t));
        let t = forms.map_or(t, |forms| forms.put(self, (over, t), is, cap));
        let t = self.as_shown(st, t);
        let t = self.as_shown(st, t);
        let t = self.as_shown_in(cx, st, t);
        let t = self.as_shown_in(cx, st, t);
        let t = self.metas.zonk_to_show(self.terms(), st, t);
        let t = self.past_the_numbered(at, st, (over, t));
        let t = self.written_out_if_small(read.flatten().unwrap_or(t));
        let t = tidy::tidy(self, &cx.k, st, t);
        let taken: usize = line.chars().take(60).map(char::len_utf8).sum();
        let term = cx.show_term_with_texts(st, self, (ready, of), texts, None);
        let term = printed.term;
        let term = self.by_live_names(st, el, &[t], depth, |scope, mentioned| {
        let terms = (refusal.message.found().iter()).filter_map(|part| match part {
        let terms = el.terms();
        let terms = el.terms();
        let terms = el.terms();
        let terms = el.terms();
        let terms = self.terms();
        let terms = self.terms();
        let terms = || {
        let terms: Vec<TmId> = (ready.iter().filter_map(printed_of))
        let text = self.src.get(at.start as usize..at.end as usize);
        let theirs = terms().map(|shown| (shown.names().len() - depth, zonked(shown.term())));
        let there = (a_form || !parts.pairs.is_empty())
        let there = self.shown_there(cx, st, &e, Asker::NOBODY);
        let these = (arguments.iter().enumerate()).filter(|(k, _)| wanted(*k));
        let through = |d: DefId| {
        let through_every_binder = || {
        let through_lets = |mut ty: TmId| {
        let tidied = |st: &mut Reader<'_, '_>, t: TmId| tidy::tidy(el, &self.k, st, t);
        let toks = &self.toks.toks;
        let toks = (!self.toks.minted).then_some(&self.toks.toks)?;
        let told = |l: u32| {
        let told = |v: &&NotInScope| !self.not_in_scope.iter().any(|w| w.name == v.name);
        let told: Option<Vec<_>> = mentioned.into_sorted().map(told).collect();
        let told_apart = |scope: Scope<'_>, terms: [TmId; 2], one: String, other: String| {
        let too_large = std::cell::Cell::new([0u32; 2]);
        let tree = |t: TmId| {
        let ts = self.seen.terms();
        let ts = self.seen.terms();
        let ts = self.seen.terms();
        let ts = self.seen.terms();
        let ts = self.seen.terms();
        let ts = self.seen.terms();
        let ts = self.seen.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let turned = |(l, name)| {
        let turned: Vec<_> = so_named.into_iter().filter_map(turned).collect();
        let ty = match is {
        let ty = self
        let ty = self.def_read(c).expect("a row's constant is admitted").ty;
        let ty = self.stated(cx, &data.sorts[sort.sort as usize].name);
        let typed = typed.put((ts, self.seen.stack()), e.arity, t);
        let under_a_face = "this stands under a face or hypothesis";
        let under_a_face: Vec<TmId> = (faces.iter().map(|face| face.value))
        let under_the_telescope = |st: &mut Reader<'_, '_>, e: &meta::MetaEntry, t: TmId| {
        let undetermined = Box::new(self.undetermined_as_data(m));
        let unfolding = el.named_for(
        let unnameable: Vec<(u32, TmId)> = (0..n)
        let unnamed = names.not_in_scope_in(&text, &|l| cx.made_for(self, l), &|l| {
        let unnamed: Vec<usize> = (0..scope.depth()).filter(|&l| !scope.shown(l)).collect();
        let unopened = depths.min().map_or(0, |least| (-least).max(0) as usize);
        let unwritable_at = |st: &Reader<'_, '_>, c: &unify::Constraint| {
        let v = at.put_all(st, v);
        let v = st.solved(v);
        let value = st.eval(beneath, moved.ok()?);
        let var = |level: u32| {
        let variable = |level: u32, around: u32| ts.add(Tm::Var(Ix(around - 1 - level)));
        let variable = |over: u32, level: u32, under: u32| {
        let variables: ContextVariables = (
        let variables: Vec<(u32, TmId)> = named.into_iter().filter_map(over_all).collect();
        let variables: Vec<_> = (cx.into_iter())
        let waiting = self.metas.waiting_for_holes(self.terms());
        let waits_for = line.iter().map(|it| by_a_path(&it.1)).collect();
        let wanted = |k: usize| {
        let wanted = |st: &Reader<'_, '_>, of: Val| {
        let what = crate::matter::NotYet::of(
        let what = if what == "`_`" {
        let what = match of {
        let what_no_text_can_write = |st: &mut Reader<'_, '_>, t: TmId| {
        let who = match also_generated {
        let whole = (openers.iter().chain(&closers)).fold(sp, |whole, tok| whole.join(tok.span));
        let whole = (self
        let whole = self.whole_name_of(head.kernel)?;
        let whole = self.written_at(site);
        let whole = |of: antt_terms::syntax::MetaId| {
        let wholes = (self.nearest(MOST_PAIRS_LOOKED_AT))
        let wholes = wholes.collect();
        let whose = self.not_in_scope(&shown).then(holed).also_naming(places);
        let whose = self.open_levels_in(&e, &said).then(whose);
        let why = match e {
        let why = why.into().clause();
        let wide = record.types_of(wide);
        let within = self.seen.types_within();
        let within = toks[first..after].iter().filter(written);
        let words =
        let words = crate::message::Part::MayDo(may);
        let words = format!(
        let writable = (!defined.is_empty()).then(|| made.reach.writable_in(ts, made.depth))?;
        let writable = self.writable(el);
        let written =
        let written =
        let written = if scan && self.scope.depth() < depth {
        let written = node.and_then(|node| self.name_in_the_text(node));
        let written = surface.filter(|w| &*terms.name_str(*w) != "_");
        let written = ts.add(Tm::Var(index));
        let written = WrittenAs::Whole(written, here, TypeTold::ByThePlace);
        let written = WrittenHere::default();
        let written = WrittenHere::of_values(cx.k.env());
        let written = WrittenHere::of_values(cx.k.env());
        let written = |level: u32, around: u32, fits: bool| {
        let written = || {
        let written_at = |el: &Self, c: &unify::Constraint| {
        let written_at: Map<Name, usize> = (writable.iter().zip(0..))
        let written_now = of_a_goal();
        let zonked = |t| (self.metas).zonk_to_show_what_the_kernel_shows(self.terms(), t);
        lets.map(|l| (l, self.k.value(st, n - 1 - l))).collect()
        lets.move_to(&cx.k, st, &names.lets, names.same_lets);
        lets: &[(TmId, u32)],
        lets: &[(TmId, u32)],
        lets: &[(TmId, u32)],
        lets: &[(TmId, u32)],
        lets: Option<LetsHere<'_>>,
        level: u32,
        level: u32,
        level_name: impl Fn(&LevelParam) -> String,
        level_names: &[std::sync::Arc<str>],
        level_names: Vec<std::sync::Arc<str>>,
        level_names: Vec<String>,
        levels
        levels.dedup();
        levels.extend(self.display.passed_over.iter().map(|it| it.0.0));
        levels.sort_unstable();
        levels: &[Lvl],
        levels: &[Lvl],
        levels: &[Option<u32>],
        Lin::binder_steps(self.lin.as_deref(), self.k.lvl().0)
        line: &[(DefId, String)],
        lines: &crate::span::LineMap,
        lines: &crate::span::LineMap,
        lines: &crate::span::LineMap,
        lines: &crate::span::LineMap,
        live.0.sync(cx, st, self);
        LiveNames {
        looked_at: usize,
        loop {
        loop {
        loop {
        Lvl(noted.map_or(0, |step| step.binds))
        lvl: Lvl,
        lvl: u32,
        m: antt_terms::syntax::MetaId,
        m: antt_terms::syntax::MetaId,
        m: antt_terms::syntax::MetaId,
        m: antt_terms::syntax::MetaId,
        m: antt_terms::syntax::MetaId,
        m: antt_terms::syntax::MetaId,
        made
        Map::<_, u64>::default(),
        match &self.whole_types {
        match (head(a), head(b)) {
        match at.holds_in(self.src) {
        match ev {
        match free {
        match hidden {
        match kernel {
        match left_out {
        match meta::a_metavariable_in(ts, t).and_then(|_| size()) {
        match o {
        match o.head {
        match on.iter().find(|b| !self.metas.is_hole(**b)).or(on.first()) {
        match open {
        match open {
        match open {
        match origin {
        match over == read.depth {
        match said.is_empty() {
        match sealed {
        match self
        match self.a_projection_follows(site) {
        match self.ast.get(named) {
        match self.constructor_of_the_sort_like(tok, sort, in_a_match) {
        match self.ready_to_show(cx, st, None, &f, false, &Default::default()) {
        match self.ready_to_show(cx, st, None, v, decided, &written) {
        match self.seen.hides_a_library(&self.place(), library) {
        match self.seen.out_of_reach(name) {
        match self.signature_state {
        match self.terms().get(self.head_behind(d)?) {
        match self.terms().get(ty) {
        match self.the_solvers_reason_as_data(e) {
        match self.toks.kind(tok) {
        match step {
        match termmap::size_at_most(self.terms(), t, SHOWN_STEPS as usize) {
        match terms.get(head) {
        matched: impl IntoIterator<Item = Lvl>,
        matched: impl IntoIterator<Item = Lvl>,
        members().unwrap_or_default()
        mentioned: bool,
        met
        met += 1;
        met.retain(|d| !(omega_is_named && read(*d)));
        met: &[DefId],
        met: Vec<DefId>,
        met: Vec<DefId>,
        meta::NamedLets::of_here(self, st, &fit, in_a_goal)
        metas.extend(more);
        metas.unsolved_in(ts, t, &mut self.terms);
        metas.unsolved_in(ts, t, &mut self.terms);
        metas.unsolved_levels_in(ts, t, &mut self.levels);
        metas.written_levels_in(ts, t, &mut self.levels);
        more: &[Val],
        more: &[Val],
        most: usize,
        msg: impl Into<crate::message::Message>,
        mut binders: impl Iterator<Item = &'b ImplicitBinder> + Clone,
        mut bound: Vec<super::Bound>,
        mut names: ContextNames,
        mut refusal: ElabError,
        mut steps: Option<Vec<LiveStep>>,
        n: u32,
        name: &str,
        name: impl Fn(seen::Row<'_>, &ast::Passes) -> String,
        name: Name,
        name: Name,
        name: Name,
        name: Name,
        name: String,
        nameable: bool,
        named.retain(|&level| definition_in(st, env, depth, level).is_some());
        named: &[(antt_terms::syntax::MetaId, Lvl)],
        named: crate::matter::NamedItem,
        names
        names
        names.helpers = el.helpers_for(self, &full_terms(&lines));
        names.helpers = el.helpers_for(self, &Vec::from_iter(terms.iter().map(|it| it.1)));
        names.same_lets = names.lets.len();
        names.scope.begin_batch();
        names.scope.end_batch();
        names.sync(cx, st, el);
        names.sync(self, st, el);
        names.too_large = (0..n)
        names.under_a_face.extend(under_a_face);
        names: &ContextNames,
        names: ContextNames,
        names: ContextNames,
        names: ContextNames,
        names: impl Iterator<Item = (Lvl, [TmId; 2])>,
        native: bool,
        nearest_first: bool,
        NfJob {
        None
        None
        note.joins(&mut self.notes);
        noted.unwrap_or_else(through_every_binder)
        numbers: &antt_text::print::MetaNumbers,
        numbers: &antt_text::print::MetaNumbers,
        o: &crate::scope::OpenedHere,
        of: crate::matter::reason::Waits,
        of: Option<&Val>,
        Ok((t, found))
        Ok(anew.then(|| self.as_the_text_writes_at_the_end(st, of, (over, filled), is)))
        Ok(NfSpec {
        Ok(out)
        Ok(spec)
        Ok(spec)
        omega_is_named: bool,
        open.levels.retain(|p| {
        open: meta::Undetermined,
        open: meta::Undetermined,
        Option<antt_terms::syntax::MetaId>,
        or_near: bool,
        or_near: bool,
        origin.described_under(self.head_in_the_text(origin).as_deref())
        out
        out.extend(under_goals.into_iter().map(|(_, blank)| blank));
        out.into_iter().map(Option::unwrap_or_default).collect()
        p: antt_terms::level::LevelParam,
        p: antt_terms::level::LevelParam,
        p: antt_terms::level::LevelParam,
        Part::tell_apart(&mut one, &mut other, |x, y| x.print() == y.print());
        past_the_bound: bool,
        Pens { printer, copier }
        pens.with_output_cap(cap)
        phi: &Val,
        pieces: &[Val],
        pieces: &[Val],
        place
        Place {
        Place {
        place.asking(of, st, shown, |at, st| {
        place: &Place,
        place: &Place,
        place: &Place,
        place: &Place,
        place: Option<(&Cx, ShownThere)>,
        place: Option<(&Cx, ShownThere)>,
        placed(&self.functions_in_hand(), None)
        places.append(&mut level_places);
        printed: &[(TmId, ContextNames)],
        printed: &[(TmId, ContextNames)],
        printed: &[Printed],
        printed: &[Printed],
        printed: &Printed,
        printed: &Printed,
        printed: &str,
        private: impl Iterator<Item = (Lvl, Val, TmId)>,
        put.map_or(t, |it| it.0)
        put.ok()
        put: impl FnOnce(&Asking<'_>) -> TmId,
        question: impl FnOnce() -> Q,
        quoted: &str,
        Rc::make_mut(&mut self.shared)
        Reach {
        read: &[(TmId, u32)],
        read: &[(TmId, u32)],
        read: &Result<TmId, Part>,
        read_back_a_graph_to_show(k, st, ty, &[], (None, lets), steps)
        read_back_as_far_as_it_goes(&self.k, st, ty, v, &[], SHOWN_STEPS).or_else(|so_far| {
        reason = "as Seen::copier: each caller says why it needs no read, or calls Seen::printed"
        reason = "said_by_the_kernel calls Seen::printed beside each copy"
        reason = "the name of an item that the value holds, for data beside a refusal"
        record: antt_terms::syntax::RecordId,
        record: antt_terms::syntax::RecordId,
        record: antt_terms::syntax::RecordId,
        record_of_a_type_by_now(st, &el.metas, el.terms(), self.k.lookup(st, index)?.ty)
        refusal
        refusal
        refusal
        refusal.related.extend(asked);
        refusal: &ElabError,
        refusal: &mut ElabError,
        refusal: &mut ElabError,
        refusal: &mut ElabError,
        refusal: Option<&ElabError>,
        refuse: impl Fn(error::Legend) -> ElabError,
        Rendered {
        reqs.extend((opened.iter()).flat_map(|(_, head, ty)| [(full, *head), (full, *ty)]));
        reqs.extend(assumed.iter().map(|(t, d)| (*d as usize, *t)));
        reqs.extend(fields.iter().map(|(.., ty)| (full, *ty)));
        reqs.extend(goal.map(|g| (full, g)));
        return AtSight::Data(SortRef { data, sort });
        return record_of_a_type(st, ty);
        return soon.ok();
        room.set(left);
        room.set(room.get().checked_sub(1)?);
        root: &Cx,
        Run {
        said_by_the_kernel(
        says_something: &mut dyn FnMut(&WrittenFor) -> bool,
        scope.restore(before);
        scope.swap_records(&mut records);
        scope.swap_records(&mut records);
        scope.under_a_face = faces.iter().map(|it| it.1).collect();
        scope: &mut crate::live_scope::LiveScope<'_>,
        second: &Val,
        second: &Val,
        seen: seen::Seen<'a>,
        seen: seen::Seen<'g>,
        seen: seen::Seen<'g>,
        self.amb.opaque_fns.iter().map(one).collect()
        self.amb.opaque_fns.iter().rev().find(|o| o.0 == tok)
        self.amb.opened_in_a_guest = opened;
        self.amb.opened_in_a_guest.as_ref().unwrap_or(&self.opened)
        self.ast.span(t)
        self.bind_id(st, name, BinderId::NONE, ty)
        self.bodies_read.note(&st.reads());
        self.built.get_or_init(|| {
        self.by_live_names(st, el, &[t], depth, |scope, mentioned| {
        self.by_live_names(st, el, terms, depth, |scope, mentioned| {
        self.by_place.get_or_init(|| {
        self.checkpoints += 1;
        self.claiming([name], Some(self.lvl()))
        self.claiming(names.filter(claimed), Claimed::NOT_KNOWN)
        self.comparing = Some(sink);
        self.compute_sides_later_over(cx, None, st, at, "type", sides, &printed, [v]);
        self.compute_sides_later_over(cx, None, st, at, what, sides, printed, values);
        self.constructor_of_the_sort_like(tok, self.data_type_seen(st, ty)?, or_near)
        self.dead.push(DeadText {
        self.deciding = Some(sink);
        self.define_as(st, name, id, ty, v, AsElaborated::default())
        self.define_as(st, name, id, ty, v, elaborated)
        self.define_hidden_as(st, name, ty, v, AsElaborated::default())
        self.definition_at(st, lvl).is_some()
        self.display.left_behind.has(level)
        self.display.unnamed_hyps.in_order()
        self.displaying_a_clause(hidden, matched, unnamed_hyps, Default::default())
        self.fill_in_hover_types(root, st);
        self.fill_in_the_jobs(root, st, &mut jobs);
        self.fill_to(cx, st, el, n, true);
        self.filled = self.scope.depth() - before;
        self.form = self.form.take().or(more.form);
        self.gathers = what;
        self.goals_changed_from(0);
        self.goals_kept = Some(sink);
        self.hold(cx, el);
        self.hovers_asked_for.update(|spent| spent + cost);
        self.info.push(Info {
        self.info.push(Info {
        self.info.push(Info {
        self.is_empty()
        self.item_spelled(Some(whole), said.to_string(), said.is_a_mark())
        self.item_spelled(Some(whole), said.to_string(), said.is_a_mark())
        self.item_spelled(Some(whole), said.to_string(), said.is_a_mark())
        self.item_spelled(whole, self.source_of(t), false)
        self.item_spelled(whole, spelled, false)
        self.item_spelled(whole, written.to_string(), false)
        self.job_over(el, kinds, goal, names, wide, lets)
        self.k.lvl()
        self.kept = Some((cx.reach(), cx.lvl().0, cx.k.theory().clone()).into());
        self.kernel_error_by(e, fallback, there.map(|there| (cx, there)))
        self.levels.retain(|p| occurs(&level_name(p), true));
        self.looked_at_quietly(|metas, ts| metas.something_is_open_but_in(ts, t, &|_| false))
        self.metas.came_through.set(before);
        self.metas.level_meta_legend_under(p, written)
        self.name_as_written_in(ast, node)
        self.name_in_the_text(node?)
        self.named_as_stated(None, whole)
        self.named_at(label.tok).of_an_instance(label.instance)
        self.named_so(&crate::names::label(label), None)
        self.names = self.names.take().or(more.names);
        self.naming_a_member(t, |row, _| crate::names::shown(row.name).into_owned())
        self.naming_a_member(t, |row, passes| {
        self.nf_jobs = jobs;
        self.nf_jobs = jobs;
        self.nf_jobs.push(NfJob {
        self.not_admitted = sink;
        self.not_in_scope = rest.into();
        self.not_in_scope.extend(later);
        self.not_in_scope.extend(more.into());
        self.not_in_scope.extend(more.not_in_scope);
        self.note_field(label, record, k, InfoKind::Label);
        self.note_field(label, record, k, InfoKind::Projection);
        self.note_once(Note::new(at, NoteKind::VariableLikeAConstructor, note));
        self.note_reads(st);
        self.note_the_arrows(cx, st, [at], &[ty], kind, below);
        self.note_the_terms_that_wait(refusal.map(|it| it.span));
        self.noted.get_or_init(|| {
        self.open_as(m, crate::matter::reason::StandsFor { a_part: false, of })
        self.open_as(m, self.described_as_data(m))
        self.outer.is_none() && self.noted.borrow().is_empty() && self.hypotheses.borrow().is_none()
        self.printed
        self.printed.append(more.printed);
        self.put(el, st, &WrittenHere::default(), false, (self.k.lvl().0, t))
        self.put_in_a_record(at, st, (over, t), InARecord::Type)
        self.put_in_a_record(el, st, &asked, true, t, InARecord::Face(Some(ty)))
        self.put_in_a_record(el, st, asked, is_tidied, term, InARecord::Type)
        self.putting(el, asked, false, (over, InARecord::Type), |at| {
        self.putting(el, asked, is_tidied, (term.0, is), |at| {
        self.read(at, st);
        self.read.get_or_init(|| {
        self.record_info
        self.render(st, el, goal, faces, hole)
        self.said_by_the_ways_to(item, name)
        self.say_so_by(&unfold::HeldByLets::at(cx, self), Some(cx), refusal);
        self.scope.as_mut().expect("the first step begins a scope")
        self.scope.assign(lvl, &b);
        self.scope.push(&b);
        self.scope.restore(mark);
        self.seen.at_place(self.seen.copier(), &self.place())
        self.seen.data_read(id)
        self.seen.def_body_read(id)
        self.seen.def_read(id)
        self.seen.for_a_refusal_alone(|seen| {
        self.seen.for_a_refusal_alone(|seen| {
        self.seen.record_read(id)
        self.seen.terms()
        self.seen.types_within().is_some() || text.match_indices(opens).any(an_argument)
        self.settle_at(st, el, &el.place())
        self.settle_for(st, (el, el.seen), place)
        self.show_term_at(st, el, t, self.k.lvl().0)
        self.show_term_placed(st, el, t, depth, cap, &el.place())
        self.show_term_within(st, el, t, depth, None)
        self.shown(cx, st, v, false).0
        self.shown(cx, st, v, true)
        self.shown_together(cx, st, None, [first, second], true, false)
        self.shown_together(cx, st, ty, [first, second], true, true)
        self.shown_together_naming(cx, st, None, sides, true, true, &[], more)
        self.shut_among(cx, &met).0
        self.side_jobs.clear();
        self.side_jobs.retain(own);
        self.so_far()
        self.spans.entry(id).or_insert(span);
        self.spent.set(self.spent.get() + (st.steps() - began));
        self.stated(None, name)
        self.stated(Some(cx), name)
        self.step(|| LiveStep::Assign(lvl, b));
        self.step(|| LiveStep::Checkpoint);
        self.step(|| LiveStep::Printed(n));
        self.step(|| LiveStep::Push(b));
        self.step(|| LiveStep::Restore(n));
        self.step_defining(ev, AsElaborated::default())
        self.stuck_at(cx.k.theory(), st, v)
        self.surface.by_id(id)
        self.tell_the_sides_their_variables(cx);
        self.terms().for_each_reachable(&[t], |_, _| nodes += 1);
        self.terms().for_each_reachable(terms, |_, node| {
        self.terms().for_each_reachable(terms, |_, node| {
        self.terms().name("_")
        self.terms().name(self.text(t))
        self.terms.is_empty() && self.levels.is_empty() && self.decided.is_empty()
        self.terms.retain(|m| {
        self.the_solvers_reason(e).into()
        self.the_text_writes(value, written, None);
        self.the_text_writes(value, WrittenAs::Name(name), None);
        self.the_text_writes(value, WrittenAs::Term(written, self.lvl()), None);
        self.the_text_writes(value, WrittenAs::Whole(written, self.lvl(), told), None);
        self.then_whose(self.the_solvers_reason(e), metas).into()
        self.then_whose(why.clause(), metas).into()
        self.toks.text(self.src, t)
        self.unnamed_hyps.extend(more.unnamed_hyps);
        self.waiting.dedup();
        self.waiting.extend(waiting);
        self.waiting.retain(|lvl| *lvl < depth);
        self.waiting.sort_unstable();
        self.waits_on_as(cx, st, ty, crate::matter::reason::Waits::AType)
        self.where_names = where_names(|name| self.text(name), functions.iter().copied());
        self.whose_blanks(&open)
        self.writable_or_generated_in(terms, false)
        self.written.clone()
        self.written.is_a_leafs.then(|| WrittenAt {
        self.written.names.borrow_mut().push(level);
        self.written.noted.borrow_mut().push(noted);
        self.written.part(level).is_some()
        show: impl FnOnce(&mut crate::live_scope::LiveScope<'a>, Vec<usize>) -> R,
        shown
        shown
        shown: &ShownMetas,
        shown: &ShownMetas,
        shown: Name,
        shown_in: &Cx,
        ShownMetas {
        shut.sort_by(|one, other| one.0.cmp(&other.0));
        sides
        sides: [&str; 2],
        sides: [&Val; 2],
        sides: [&Val; 2],
        sides: [&Val; 2],
        sides: [(&str, &str); 2],
        sides: [(&str, &str); N],
        sink.borrow_mut().clear();
        sink.borrow_mut().take();
        sink.by_then.replace(None);
        sink.failed.replace(None);
        sink.replace(None);
        sink.shown.replace(None);
        sizes: &mut crate::hash::Map<TmId, (u64, bool)>,
        sizes: Option<&mut crate::hash::Map<TmId, (u64, bool)>>,
        skeleton: &[Option<ImplicitBinder>],
        solved_except: Some(kept),
        Some(
        Some(
        Some(
        Some((answer?, list))
        Some((at, *name, telescope.clone()))
        Some((i, ty))
        Some((name, unfold::waits_for(self.terms(), ty, &holds, &symbol)))
        Some((name.clone(), these.collect::<Vec<_>>())).filter(|(_, these)| !these.is_empty())
        Some([one, other])
        Some(antt_terms::syntax::Ix(self.k.lvl().0 - 1 - lvl.0))
        Some(behind().unwrap_or(d))
        Some(Box::new(said))
        Some(ElabError::of(self.toks.span(label.tok), finding))
        Some(match node {
        Some(match self.seen.names_a_part_at(&self.place(), &name) {
        Some(module.to_string())
        Some(Rc::new(Lin {
        Some(read.map_or(node, |it| crate::elab::termmap::shifted(ts, it, 0, under)))
        Some(self.forms.get_or_init(|| held().into()))
        Some(self.job_to_show_computed(cx, st, at, printed, false))
        Some(ShownThere {
        Some(super::NamedHead {
        Some(TextKey(std::ptr::from_ref(self.ast) as usize, first))
        sort: SortRef,
        Span,
        span: Span,
        span: Span,
        span: Span,
        spec.types = types_named_by((&self.k, &lets), st, el.terms(), &spec);
        spelled: String,
        src: &'a str,
        st.m.view(v),
        st.quote_as_a_graph(k.q().until(until), here, how),
        st.quote_sharing(k.q(), (None, v), Some(&[]))
        st.step();
        st.step(); // (as `bind_id`)
        st.step(); // (as `bind_id`)
        st.step(); // (as `bind_id`)
        st.step(); // (as `bind_id`)
        st.ts.each_child(t, &mut |part| match sizes.get(&part) {
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        stand
        stands_for: crate::matter::reason::StandsFor,
        std::cell::RefCell<(Vec<(Entered, Cx, Val)>, Map<Entered, usize>)>,
        std::iter::successors(Some(self), |leaf| leaf.outer.as_deref()).take(most)
        std::mem::take(&mut self.idle).tell_what_holds_in_some_cases_only(&mut self.notes);
        struct Line {
        surface: Option<Name>,
        t
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmRef,
        t: TmRef,
        term.into()
        term: (u32, TmId),
        term: (u32, TmId),
        terms.iter().for_each(|&t| el.seen.printed(t));
        terms.iter().for_each(|(_, t)| el.seen.printed(*t));
        terms: &[(usize, TmId)],
        terms: &[TmId],
        terms: &[TmId],
        terms: &[TmId],
        terms: &[TmId],
        terms: &[TmId],
        terms: &Terms,
        terms: &Terms,
        texts: antt_text::copy::Texts,
        texts: antt_text::copy::Texts,
        these: crate::elab::shows::matches_sem::given::Hypotheses,
        tok: TokIx,
        tok: TokIx,
        tok: TokIx,
        toks: &'a Tokens,
        told.sort_by_key(|(failure, _)| failure.span.start);
        told: &[determined::Told],
        told: TypeTold,
        ts.add(match st.m.node(t) {
        ts.for_each_reachable(&[t], |_, node| {
        ts.for_each_reachable(&[t], |_, node| {
        ts: &Terms,
        ts: &Terms,
        ty: Option<Val>,
        ty: Option<Val>,
        ty: Option<Val>,
        ty: Option<Val>,
        ty: Option<Val>,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty_tm: Option<TmId>,
        type AtThePlace = (
        type Placed = (TmId, Vec<Name>, Vec<std::sync::Arc<str>>, Vec<bool>);
        type Records<'s> = &'s [Option<antt_text::copy::TypeHead>];
        type Scope<'s> = (&'s [Name], Records<'s>, &'s [Telescope], &'s [bool]);
        unnamed: &[NotInScope],
        unnamed_hyps: impl IntoIterator<Item = Lvl>,
        unnamed_hyps: impl IntoIterator<Item = Lvl>,
        unwritable: &[bool],
        use antt_terms::error::Part as Said;
        use antt_terms::store::Resource::{Steps, StoreBytes, Toil};
        use antt_terms::syntax::Ix;
        use antt_terms::syntax::Ix;
        use antt_text::copy::Referent;
        use antt_text::show::Spelling;
        use antt_text::show::Spelling;
        use antt_text::show::Spelling;
        use antt_text::show::Spelling;
        use antt_text::show::{Item, Node, Syntax, variables_shown};
        use crate::ast::{Arg, Tm, TmRef};
        use crate::ast::{Head, Tm};
        use crate::ast::{Head, Tm};
        use crate::matter::cannot_infer::{Finding, Mentioned};
        use crate::matter::clauses::FirstOpen;
        use crate::matter::MetaName;
        use crate::matter::NamedItem;
        use crate::matter::reason::Origin as Data;
        use crate::matter::reason::Unnamed;
        use crate::matter::reason::{Clause, Decided, Shown};
        use crate::matter::reason::{Clause, OfAModule, Shut};
        use crate::matter::reason::{Clause, Remedy};
        use crate::matter::reason::{Edit, LevelShown, Solvers, Sortless, StandsFor, Who};
        use crate::matter::{MetaName, NotYet, Outstanding};
        use crate::matter::{NotYet, Outstanding};
        use crate::matter::{NotYet, Outstanding};
        use crate::matter::{NotYet, Outstanding};
        use crate::matter::{NotYet, Outstanding};
        use crate::report::ConstraintKind as CK;
        use crate::report::{CutBy, DATA_CAP, PRINT_CAP};
        use crate::session::ArgumentPlace::{FromTheEnd, FromTheStart};
        use crate::token::TokKind::{LParen, ProjName, ProjNum, RParen};
        use crate::token::{Rw, TokKind as K};
        use meta::StandInState as S;
        use std::sync::Arc;
        use unify::UnifyError as U;
        v = st.peek(st.m.part(v, 0));
        v: &Val,
        v: &Val,
        v: &Val,
        v: &Val,
        v: Val,
        v: Val,
        v: Val,
        v: Val,
        value: Val,
        value: Val,
        value: Val,
        values: [Val; 2],
        values: [Val; N],
        Variables::OfLets(LetsHere {
        Vec::from_iter((0..self.lvl().0).filter(|l| self.display.matched.has(Lvl(*l))))
        Vec<Part>,
        Vec<String>,
        what: &str,
        what: &str,
        what: &str,
        what: &str,
        while !whole.is_char_boundary(end) {
        while let meta::Origin::Pruned { from, .. }
        while let meta::Origin::Pruned { from, .. }
        while let Some(&(id, name, depth)) = cx.display.no_entry.get(self.held.len())
        while let Some((t, over)) = todo.pop() {
        while let Some(clauses) = todo.pop() {
        while let Some(h) = fresh.pop() {
        while let Some(l) = at {
        while let Some(leaf) = at {
        while let Some(node) = cur {
        while let Some(node) = todo.pop() {
        while let Some(Ok(mut above)) = next.map(Rc::try_unwrap) {
        while let Some(Ok(mut leaf)) = next.map(Rc::try_unwrap) {
        while let Some(phi) = work.pop() {
        while let Some(t) = todo.pop() {
        while let Tm::App(f, _) = terms.get(head) {
        while let Tm::App(f, a) = terms.get(head) {
        while self.scope.depth() < depth {
        while yes + 1 < no {
        whole.map_or_else(|| self.name(tok), |whole| self.terms().name(&whole))
        whole: Option<&str>,
        whole: Option<&str>,
        whose
        whose: Vec<(Lvl, Option<Name>)>,
        why.then(more)
        why: impl Into<error::Why>,
        wide: bool,
        wide: bool,
        wide: bool,
        wide: bool,
        writable: &[Option<Name>],
        writable: &Rc<[meta::Writable]>,
        writable_by(&self.surface, &self.display, n, terms, who)
        writes_the_projection(head, self.written_at(site))
        written: &[Option<(Lvl, Name, Option<TmId>)>],
        written: &WrittenHere,
        written: &WrittenHere,
        written: Name,
        written: Written<'_>,
        written: WrittenAs,
        WrittenHere {
        WrittenHere {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        | meta::Origin::Projected { from, .. } = root
        | meta::Origin::Projected { from, .. } = root
        | meta::Origin::Refined { from, .. }
        | meta::Origin::Refined { from, .. }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = shown_there;
        } else if el.unfolds.as_ref().is_some_and(lifted) {
        } else if let Some(con) = &o.stated_by {
        } else if o.param.is_empty() {
        } else {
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
        }))
        }));
        }));
        }));
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        })[0]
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
        }];
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::type_complexity)]
    #[allow(clippy::type_complexity)]
    #[allow(clippy::type_complexity)]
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
    #[cold]
    #[expect(
    #[expect(
    #[expect(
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
    #[inline(never)]
    #[inline(never)]
    (k, lets): (&KCxt, &[u32]),
    (kind_of(st, e) == LevelKind::Term && st.var_lvl(e) != Some(Lvl(lvl))).then_some(e)
    (lets, below): (Option<&meta::NamedLets>, u32),
    (names_through, lets): (Option<&dyn Fn(DefId) -> bool>, Option<LetsHere<'_>>),
    (sizes[&graph] <= 4 * steps).then_some(())?;
    (st.steps() <= until).then_some(t)
    (ty, v): (Option<Val>, Val),
    )
    ) -> &[(WrittenPair, Val)] {
    ) -> (
    ) -> ((String, Noted, bool), Option<crate::report::CutBy>, bool) {
    ) -> (crate::matter::MetaName, crate::matter::NotYet) {
    ) -> (crate::matter::reason::LevelShown, error::Related) {
    ) -> (crate::message::Parts, Vec<Part>, Vec<String>, error::Legend) {
    ) -> (ElabError, Part) {
    ) -> (Option<crate::matter::reason::Solvers>, Vec<error::Related>) {
    ) -> (Option<RecordId>, Vec<FieldAt>) {
    ) -> (Part, Few<NotInScope>, Option<Printed>) {
    ) -> (Part, Few<NotInScope>, Printed) {
    ) -> (Part, Part, ShownMetas) {
    ) -> (Part, ShownMetas) {
    ) -> (Part, ShownMetas, Option<TmId>) {
    ) -> (Parts, error::Related) {
    ) -> (Pens<'e>, LiveNames<'a>) {
    ) -> (Pens<'e>, LiveNames<'a>) {
    ) -> (Pens<'e>, LiveNames<'a>) {
    ) -> (read_again::Around, Vec<(Option<usize>, TmId)>) {
    ) -> (String, Part, Few<NotInScope>) {
    ) -> (TmId, bool) {
    ) -> (Vec<(Part, Vec<String>)>, ContextNames) {
    ) -> (Vec<(Part, Vec<String>)>, ContextNames) {
    ) -> (Vec<(TmId, u32)>, Vec<TmId>) {
    ) -> (Vec<crate::matter::NamedItem>, bool) {
    ) -> (Vec<Part>, ContextNames) {
    ) -> [(Part, ShownMetas); 2] {
    ) -> [(Part, ShownMetas); 2] {
    ) -> [(Part, ShownMetas); 2] {
    ) -> antt_text::show::Term {
    ) -> bool {
    ) -> crate::live_scope::LiveBinder {
    ) -> crate::live_scope::LiveScope<'g> {
    ) -> crate::matter::clauses::FirstOpen {
    ) -> crate::matter::clauses::Open {
    ) -> crate::matter::clauses::Open {
    ) -> crate::matter::clauses::Undetermined {
    ) -> crate::matter::NamedItem {
    ) -> crate::matter::NamedItem {
    ) -> crate::matter::NamedItem {
    ) -> crate::matter::reason::Clause {
    ) -> crate::matter::reason::Stretch {
    ) -> crate::message::Parts {
    ) -> crate::message::Place {
    ) -> Cx {
    ) -> Cx {
    ) -> Cx {
    ) -> Cx {
    ) -> Cx {
    ) -> Cx {
    ) -> Cx {
    ) -> Cx {
    ) -> DecidingGuard {
    ) -> Elab<'a> {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> ElabError {
    ) -> EResult<Vec<meta::Unsolved>> {
    ) -> error::Legend {
    ) -> error::Legend {
    ) -> error::Legend {
    ) -> error::Legend {
    ) -> impl Into<crate::message::Parts> + use<> {
    ) -> LiveNames<'g> {
    ) -> NfJob {
    ) -> NfJob {
    ) -> Option<&'a antt_terms::record::RecordDecl> {
    ) -> Option<&'b ImplicitBinder> {
    ) -> Option<(antt_terms::syntax::Ix, Val)> {
    ) -> Option<(Name, BinderId)> {
    ) -> Option<(R, WrittenNow)> {
    ) -> Option<(SortRef, Option<String>, GlobalId)> {
    ) -> Option<(SortRef, Option<String>, GlobalId)> {
    ) -> Option<(TmId, Val)> {
    ) -> Option<(TmId, Vec<Name>)> {
    ) -> Option<(Vec<(u32, TmId)>, TmId)> {
    ) -> Option<[Part; 2]> {
    ) -> Option<antt_text::copy::TypeHead> {
    ) -> Option<Box<crate::matter::reason::Clause>> {
    ) -> Option<ElabError> {
    ) -> Option<meta::NamedLets> {
    ) -> Option<Name> {
    ) -> Option<NfJob> {
    ) -> Option<Part> {
    ) -> Option<Reprint> {
    ) -> Option<ShownThere> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Part {
    ) -> Part {
    ) -> Pens<'e> {
    ) -> R {
    ) -> R {
    ) -> Rendered {
    ) -> Rendered {
    ) -> Result<(TmId, bool), antt_terms::store::ResourceLimitExceeded> {
    ) -> Result<(TmId, ShownMetas), (Part, Option<TmId>)> {
    ) -> Result<NfSpec, String> {
    ) -> Result<NfSpec, String> {
    ) -> Result<NfSpec, String> {
    ) -> Result<NfSpec, String> {
    ) -> Result<Option<TmId>, antt_terms::store::ResourceLimitExceeded> {
    ) -> Result<TmId, Part> {
    ) -> Result<TmId, TmId> {
    ) -> ShownWith {
    ) -> ShownWith {
    ) -> String {
    ) -> String {
    ) -> String {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> Vec<(TmId, u32)> {
    ) -> Vec<DefId> {
    ) -> Vec<NfJob> {
    ) -> Vec<Option<(Name, BinderId)>> {
    ) -> Vec<Option<(Name, BinderId)>> {
    ) -> Vec<WrittenFor> {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    );
    )>,
    )]
    )]
    )]
    // (a solution can be another metavariable at arguments: a few of those are followed)
    // (a tree that doubles is found too large by its graph)
    // (each node is also tidied, copied and printed)
    // (uncounted: the walk enters `most` nodes, and is turned back at the others that stand beside them)
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    /// " — `A` is not in scope here, …": the variables that the printed terms show and that the source cannot name where the refusal stands
    /// "to decide it, write: `Q.len {a = ▢}`". An origin holds the name that the head was DECLARED
    /// ("?0", "?ℓ1"): what a reason that names those leaves for a closing clause to explain.
    /// ([`AsElaborated`]).
    /// ([`crate::report::PRINT_CAP`]), the cut marked. Else as far as a report lists a term ([`crate::report::TERM_CAP`]), as a beginning ([`Beginnings`]). With each text, the names that the print gave to those of `levels` that its
    /// ([`crate::report::waiting_note_text`] has its first words, spec §7.2 the whole form).
    /// ([`Cx::show_beneath`]). `None` if the names that the kernel hands back with a term do not begin with the binders of `cx` and then the asker's: it was asked
    /// ([`Deciding`], [`Elab::keep_question_in`]); `None`: not kept
    /// ([`Deciding`], noted by [`Elab::deciding`]): a task that unwinds at a resource limit
    /// ([`Elab::root`]), only those levels are looked at; if [`surface::Surface::named_at`] cannot tell one of them, `writable_in` answers
    /// ([`Elab::shut_here`])
    /// ([`Elab::whose`]) — all of them when the solver has no reason, else those the reason has
    /// ([`error::Related::Abstract`]).
    /// ([`LiveNames`]): the next node's context is almost always a step or two from it
    /// ([`meta::MetaCxt::hole`]).
    /// ([`NfSide::differ`]).
    /// ([`NfSide`]: two, or one that stands alone) are kept, unchanged, only when `refusal`, the error that ends the declaration, is
    /// ([`read_back_as_far_as_it_goes`]).
    /// ([`read_back_to_show_at`]).
    /// ([`record_of_a_type_by_now`]; `antt_text::copy::Variables::record`).
    /// ([`Self::as_the_text_writes_at_the_end`]).
    /// ([`Self::finish_nf_jobs`]). It is printed by the names that its context had at the first printing: the steps that
    /// ([`Self::item_to_write`]). `None`: the head is no item, or antt knows no text for it. The origin's own name is then written.
    /// ([`Self::note_the_terms_that_wait`])
    /// ([`Self::whole_types`]) it is the least of [`crate::report::DATA_CAP`], what is left of the file's room and the
    /// ([`shared_parts`]), if it is then whole. The third result says whether it was.
    /// ([`ShownMetas::not_in_scope`]), each by the name that it is shown by. A goal's context flags such a variable, and a refusal shows no context.
    /// (`?foo`) shown through a hidden entry that stands for it
    /// (`Copier::knowing_what_hides_a_library`)
    /// (`ReadKind::HeaderBrings`). `here` ([`Elab::brought_here`]): the names that `open` lines brought, and the declaration's `where`-bound
    /// (`record_info`).
    /// (`session::admit`) and an import's or a cached module's entry travels with it.
    /// (a former's levels are not looked at; a definition that may have some gets one, so that two uses of it are not taken for one)
    /// (a recursive field while a later field's type is elaborated: the kernel scopes that type
    /// (A text is held to more, which is not looked at here: each `use` line that passes the name on must say
    /// (As in [`Self::shut_in`], the `use` lines that pass a name on are not looked at.)
    /// (None for a variable or a literal, which computes to itself.)
    /// (Not inlined: its locals would enlarge its callers' stack frames, which repeat at each level of a nested term.)
    /// (Out of line: it is for a message, and if it were inlined, its locals would lie
    /// (shadowed), it is `_`, or a goal here leaves the binder out (a matched variable the cases
    /// (superseded by a match) and definitions the body cannot name. A hidden binder is shown
    /// (under [`Elab::record_info`] or [`Elab::record_projections`]; not where a repeat binder's shared type is elaborated again).
    /// (Which jobs a goal has goes by the width of its prints.)
    /// (whoever changes it then calls [`Elab::goals_changed_from`])
    /// ?1 (…): …"): the edit then reads "give that argument as …" where it would read "give it as …".
    /// [`AmbientShared::opened_in_a_guest`]
    /// [`ast::Ast::levels_at_least`] of the declaration
    /// [`BodiesRead`] of this declaration's task, as of the last [`Elab::note_reads`]
    /// [`crate::elab::Spent::solved_late`]
    /// [`crate::message::Place::range`] of this text, as a datum of a message.
    /// [`crate::report::SHOWN_CAP`]). `lets` are shown by their names.
    /// [`Cx`]'s `written`, for a comparison that waits.
    /// [`Deciding::Finished`]).
    /// [`Display`]) and `true` elsewhere: what a hole's placeholder starts from
    /// [`Elab::for_a_print`]
    /// [`Elab::opened`] in a term that was read for a host, with what is lent to that term alone, or in a block's parameters
    /// [`Elab::place`], with the names that have no entry here among its `where_names`: for a text that is printed without the live names.
    /// [`Elab::printed_early`].
    /// [`Elab::read_back_for_a_hover`].)
    /// [`Elab::show_tm`], with each node of `t` that `texts` lists shown as the text beside it (`antt_text::copy::Copier::showing_as_written`). Such a
    /// [`Elab::show_tm`], with the unsolved metavariables and level metavariables the printed
    /// [`Elab::show_tm`], with the variables that the print shows and the source cannot name, and with what a later task needs of the print.
    /// [`Elab::show_two_vals_metas_capped`] of `sides`, and with them the types `more`, values over `cx` too, all printed by one assignment of names.
    /// [`Elab::show_two_vals_metas`] for values of any size (a compiled case, in a boundary refusal), each printed no further than a
    /// [`Elab::show_val_metas`] for two such values.
    /// [`Elab::show_val_metas`]; `decided`: as for [`Elab::ready_to_show`]. The refusal that holds the print may show it computed ([`Elab::last_prints`]).
    /// [`Elab::show_val`] for a tactic, with the variables that the print shows and the source cannot name, and, if `kept`, with the term that is shown.
    /// [`Elab::show_val`], with the unsolved metavariables and level metavariables of the term read
    /// [`Elab::shown_together`]; `named`: metavariables that are shown as the variable at the level beside each; `more`: as in [`Elab::shown_together_with`].
    /// [`Filled::named`] of the node of `ast` that heads an application.
    /// [`ImplicitBinder::takes`] of a label of the text in hand.
    /// [`in_operator_form`] of the source text at `site`.
    /// [`Info::run`], in `cx`.
    /// [`meta::MetaCxt::blanks_bound_once`] of `t`, a term of a goal's record over the first `depth` variables of the context that `names` names, with the solutions
    /// [`meta::MetaCxt::level_meta_legend`], with the item as the text has it.
    /// [`meta::MetaCxt::zonk_to_show`] of `t`, a term of a goal's record, and whether the result is another term that can be
    /// [`meta::Origin::describe`], with the head as the text has it.
    /// [`NfSpec::lets`] for `goal`, a term over `n` entries of which the first are this context's. `read`: [`Rendered::lets`].
    /// [`NfSpec::opened`] and [`NfSpec::wholes`] for `goal`, a term over `n` variables, and the `lets` that it names.
    /// [`Pens::hover_text`] of `t` within [`Self::hover_cap`], and the bound that cut it. A text that passes the display's cap is given with its shared parts bound once
    /// [`Place`], of this declaration.
    /// [`Reach::guest`]
    /// [`read_back_to_show`] of a value of this context for a message; one that is too large to write out is read again with the `let`s named, as
    /// [`Reprint::to_read`] of `record`, which `anew` fills in. `types`: [`NfSpec::types`], for the variables that have no line.
    /// [`said_by_the_kernel`], its terms copied by this elaborator's copier, with the metavariables and level metavariables that it has solved substituted. `functions`: see
    /// [`said_by_the_kernel`].
    /// [`seen::Row`]'s `module.shared_with`, asked with this declaration's blocks.
    /// [`seen::Seen::copier`], also told what hides an item of the module at this declaration ([`Place`]).
    /// [`seen::Seen::data_read`].
    /// [`seen::Seen::def_body_read`].
    /// [`seen::Seen::def_read`].
    /// [`seen::Seen::record_read`].
    /// [`Self::as_shown`] of a term of `cx`, with what the text writes put for what it cannot write (matches §20.7a).
    /// [`Self::as_written`], with a member named as a call whose context is `cx` could write it in the set's place.
    /// [`Self::because`], as a clause.
    /// [`Self::compute_sides_later`] for two sides that stand over a context which extends `cx` by binders alone, with no face assumed
    /// [`Self::define_hidden`], recording `elaborated`: terms of `self` that a rule elaborated for the entry.
    /// [`Self::described`] as a datum of a message.
    /// [`Self::displaying`], at a leaf of a function's match. `arguments`: what the signature calls each, and the variable that it is here, if it is one. `so_named`: the variables in view that have
    /// [`Self::functions_in_hand`], and those that were ([`Self::were_in_hand`]): for a refusal that is told at the declaration's end.
    /// [`Self::functions_in_hand`], each at its level in the context of the clause that is being read: for a refusal of the kernel's. While a clause is read, the kernel is
    /// [`Self::is_empty`], and nothing was left behind. (Where a call runs does not turn on that.)
    /// [`Self::is_written_as_a_part`], where what the text writes is the name at the level `name`, which is defined as that variable.
    /// [`Self::is_written_for_its_value`], where `value` is a record with a private field. A goal lists the name without its value. `private`: the variables at those fields, each with its
    /// [`Self::kernel_error_in`] apart, for a refusal that quotes the kernel's words in a sentence of its own: the place, the words, and the clause on what they show.
    /// [`Self::level_place`] as a datum of a message, and the same place.
    /// [`Self::look_later_for_what_it_is_stuck_on`].)
    /// [`Self::named_as_stated`] of the constructor `c`; behind its data type, if a way leads to that alone.
    /// [`Self::named_at`] of a label, with its brackets.
    /// [`Self::named_bare`] of an item whose whole name the kernel's table holds: for a list that can be as long as a declaration, once for each error. The text is shared.
    /// [`Self::normal_form_job`] for a `goal` over a context that binds `kinds`, level by level: this one, or one that extends it by binders
    /// [`Self::normal_form_job`] for the next of [`Elab::nf_jobs`], whose types are read when the task ends ([`Postponed::of_jobs`]).
    /// [`Self::normal_form_job`] without [`NfSpec::types`], so with no step counted. `names` may also list binders beneath this context, under which `goal` stands; the job counts them as writable.
    /// [`Self::note_node_below`] of the type `A₀ → … → B` ([`Self::read_back_the_arrows`]), at each of `ats`.
    /// [`Self::note_projection`] for the label of a record term, `record { f = e }`'s `f`.
    /// [`Self::note_the_arrows`] at a type that has been read back: `t`, which stands in `cx`, from `pieces`, when the live names are those of `cx`.
    /// [`Self::note`] for a term that is printed AS RECORDED, its levels not substituted (a late
    /// [`Self::opened`] and [`Self::where_names`], for the display's question about a binder's name ([`kept_from_an_unwritable_binder`]).
    /// [`Self::opened`], as the text in hand has it.
    /// [`Self::put`] of a term of this context, at no step: by the calls as the elaborator built them, and by the values if `asked` has read them.
    /// [`Self::put`] of the calls as the elaborator built them, at no step; and whether nothing more can be put.
    /// [`Self::put`], told which part of a goal's record the term is.
    /// [`Self::put`], told which part of a goal's record the term is.
    /// [`Self::said_of`], but for what it does for a constructor that shares its name.
    /// [`Self::said`] for a sentence about a place whose context is `cx`, of an item that the reader did not write
    /// [`Self::said`] of an item that the asker holds, and not its name alone. So the ways that go down from a module's start count too, as they do in a term that is
    /// [`Self::say_what_a_form_waits_for`] at the place that `lets` is of, whose context may be gone.
    /// [`Self::settle_at`], with the copier of `seen`.
    /// [`Self::settle`], with the copier set up for `place`: the declaration's own ([`Elab::place`]), with what one text's place adds to it.
    /// [`Self::show_term_at`]; with `cap`, the printer stops once its output holds that many bytes
    /// [`Self::show_term_within`], with the copier set up for `place`.
    /// [`Self::show_term`] for a message that holds `terms` against each other: all by ONE assignment of names, as a goal record's
    /// [`Self::show_term`], with each node of `t` that `texts` lists shown as the text beside it. (The plain printer knows no such text, so the copy is
    /// [`Self::show_terms_naming`], each term printed no further than `cap` bytes.
    /// [`Self::shut_here`] for an error whose terms were not written out ([`NOT_SHOWN`]), so that there is nothing to look through: of all the
    /// [`Self::source_of`] as a datum of a message: `None` inside for what a host built, which stands in no text.
    /// [`Self::source_of`]; but of a node that stands for a member of a set, which is written in no text, the name that the member
    /// [`Self::step`] for the `Bind` of an entry for which something was elaborated.
    /// [`Self::stuck_on`] where `ev` stands.
    /// [`Self::then_whose`] for an [`error::Why`]; the result is a `Why` too.
    /// [`Self::to_show_computed`]'s job, of any term; with `always`, also of one in which nothing can compute.
    /// [`Self::waits_on`]; `of`: whether `ty` is a type, or a value that was wanted in head form.
    /// [`Self::whose`] without the clause about variables.
    /// [`Self::writable_in`]; `also_generated`: with the binders whose names a front end generated. No text writes such a name, but whoever built the tree can cite the binder:
    /// [`Self::writable`] by the binders' own names, whatever a host lends them under; with each name, its binder's id.
    /// [`Self::zonk_at_the_end`] is: a resource limit met here costs the `let`s and nothing else.
    /// [`SHOWN_STEPS`] scaled from a message's cap to this hover's. (The hover's cap is one byte under the bound that it was made from.)
    /// [`ShownMetas::form`] of `t`, a term of `cx` as it is printed.
    /// [`telescope_in_hand`]'s. So a refusal shows a recursive call as it is written, `f p`, or `f {n = 0} (qa 0)` where no printed argument tells `n`.
    /// [`types_at_sight`] of `ty`
    /// [`writes_the_projection`] of the source text at `site`.
    /// [`WrittenAt`]'s
    /// [`WrittenHere::put`] in this context, of a term over `over` variables. It may read values back, which counts steps, so a caller that shows many terms of one context hands in one `asked`.
    /// `--allow-holes` it stands by its signature alone, so no `unfolding` line makes it compute. `cx`: the refusal's context, used to spell the names; `None` where
    /// `?k` — into the reason its normal form is not shown. The jobs for a refusal's sides
    /// `?N` stands for, in the user's own text, at the term's own place, and what to do about it
    /// `as_built`: [`WrittenFor`]'s, two terms of this context.
    /// `ask`, handed this place as an [`Asking`] for a print that can show the calls of `functions`.
    /// `ask`, handed this place as an [`Asking`].
    /// `c : A [ψ ↦ u]` that is `A`. Lists an interface read.
    /// `capped`: stop printing each at a message's cap, and fill in each side's `printed` (its term
    /// `cx`: the context of the place.
    /// `decided`: also look for written placeholders a comparison solved (a second, counted read-back, so only for a message
    /// `def` counts as a lemma unless its declared type ends in a universe, a bare variable, or a data type with a constructor and no index.
    /// `matched` marked as an enclosing `elim`'s scrutinee and those at `unnamed_hyps` left out of
    /// `metas` without the metavariables and level metavariables printed as one of `named`
    /// `n ≔ suc m` inside the case that made it so); left out: the binders `display` hides
    /// `name`: its name, unless that is `_`. In what is printed it hides whatever else is so spelled.
    /// `None` if the graph takes more steps than the hover's cap allows: as many for each byte as a term that a message shows gets ([`SHOWN_STEPS`] for
    /// `None`: `t` holds no such value.
    /// `of`: the type that `t` is to be checked against, if it is. No step is counted, so an answer of the display may have chosen `t`: solutions are filled in within a bound,
    /// `parts`: the parts of a `×` type count as fields too.
    /// `place`: the context in which the kernel was asked, if the caller has it ([`Self::kernel_error_in`]).
    /// `refuse` makes the refusal around its closing clause, `why`; the note is put after that clause. If the sides are stuck on a definition that was refused, that is said in front.
    /// `root`: the context that every other context of this elaboration was made from ([`Self::root`]).
    /// `session/entry.rs` `check_group`; for a module elaborated as an import `kernel_ix`'s `expect`
    /// `Some`: what is being told stands in a body, and not in a signature
    /// `t : ty`, the value of a goal's face that this context assumes, made legible: tidied ([`tidy::tidy`]), and with what the text writes put for what it cannot write.
    /// `t` as [`Elab::show_tm`] prints it: a term that the elaborator built keeps solved metavariables folded (`KCxt::quote`); shown, they are their solutions.
    /// `t` with each call computed that gives a hypothesis to a definition which antt has numbered: that is printed as its body, where the hypothesis is used.
    /// `t` with its solved metavariables written out, unless that may be a tree of more than [`SHOWN_STEPS`] nodes. No step is counted.
    /// `t`'s child order.
    /// `t`, a hover's type over the `depth` variables of `names`, with what the text at `place` writes put for what it cannot name ([`WrittenHere`]).
    /// `t`, a term of a goal's record over `over` variables that has been filled in, with what the text writes put for what a solution has brought in and the text cannot write (matches §20.7a).
    /// `t`, a term of a goal's record, with the metavariables solved by now filled in, if that changes it and the
    /// `t`, a term of the place, with what the text writes put for each value of [`TypeTold::ByThePlace`] that stands at the type which it has where it is defined. `None`: `t` stays as it is.
    /// `t`, a term of this context that is to be SHOWN, not tidied, with what the text writes put for each value that is noted here (matches §20.7a): `Q (g n (suc m))` for `Q (hn (suc m))`. A
    /// `t`, a term over `over` variables, with what the text writes put for each value that it cannot write ([`WrittenNow::put`]).
    /// `t`, a term over the variables at `levels` of the place of the blank `e`, as the text there writes it: a part of a variable that has no name by the name that a pattern gives it, and the
    /// `t`, which stands in this context, as a hover shows it ([`Elab::hover_place`]) within `cap` bytes, by names settled afresh: what a build with debug assertions
    /// `Term`. Only a goal shows a constructor's value so: its name has a line that says what it stands for. A record's name has none, since no text can write that, and a refusal shows it too.
    /// `ty`, a type or a part of one that a hover is to show, read back as the graph that it is in memory ([`read_back_a_graph_to_show`]). A call, a stuck
    /// `unfoldable` too.)
    /// `v` read back and made legible, with what it shows; or, where it is not shown, the words that stand for it, and the term as far as it was written out, if that is why
    /// `values`: the two sides as values. They are forced to head form ([`Self::stuck_on`]; of a stuck call of a native operation at the
    /// `why`, then what each of `metas` that `why` has not named stands for.
    /// `written`: what the text writes in `cx` for what it cannot write, one for all the values of a message.
    /// `x ≔ v : A` (an index variable that a match has solved is such:
    /// `Γ, _ : A` for an anonymous binder: a kernel slot that no written name finds.
    /// `Γ, f : A` for a function being defined, while a clause of it is read with the function a variable. As [`Self::bind_hidden`], but the display is told that the text
    /// `Γ, x : A ≔ v` for a written `let x : A = t` (`v` is `KCxt::lazy` of `t`): goals under it
    /// `Γ, x : A ≔ v` with no surface slot (a definition the surface language names another
    /// `Γ, x : A ≔ v`, with a surface slot.
    /// `Γ, x : A` for a binder no written variable can name (a binder of a value being read
    /// `Γ, x : A` for a binder of the scoped tree (a written or given name, `_`, or a generated
    /// `Γ, x : A` for a binder written `written` (a `_`, usually) whose kernel binder is to be
    /// A binder is known by its level, its name and its type. So another binder of that level, name
    /// a copy of `goals` that outlives the task ([`Elab::keep_goals_in`])
    /// A face's value that would name such a binder stays as recorded.
    /// A face's value. It is well typed under its face alone, so it is evaluated only where the place assumes the face: then its type is given.
    /// a few prints of values, each with the job that unfolds it ([`Elab::keep_for_its_head`])
    /// A flag per level: `false` at the entries that what is made here leaves behind ([`Display`]). `None` if there are none.
    /// A goal for each of `holes`, which stand in text that is never elaborated, under a cofibration that reads `shown`.
    /// A goal is text from the moment that its hole is met, and little of it changes later. No verdict, step, kernel item or cache
    /// A goal's record of this context: its binders, what is assumed here (`given i = 0`), a
    /// a goal's type is ([`Self::render`]). `ty`: the type of `v`, if it is a term and the caller has it ([`read_back_to_show_at`]); the
    /// A hint for an error that wanted the type `ty` in head form and found it stuck: names the definition that `ty` waits
    /// A hover's type of `bytes` bytes has been printed: it comes off the room for whole types, if there is one.
    /// A hover's type of `bytes` bytes is kept no longer: they go back to the room for whole types.
    /// A kernel item as a datum of a message about a place whose context is `cx`: its whole name, its module, and how a term that is printed there would write it ([`Self::said_in`]).
    /// A kernel item as a datum of a message, as a sentence about this declaration states it ([`Self::stated`]); `cx`: the refusal's context, where it is at hand.
    /// A kernel item as a datum of a message, as a sentence about this declaration states it where no context is at hand ([`Self::said`]).
    /// A kernel item's name as a sentence about this declaration states it, ready to stand between backticks: as a term that is printed about the
    /// a later question replaces it while its guard lives and puts it back afterward, but a guard already alive
    /// A module's whole name as a sentence about this declaration states it: behind `package.` where something nearer than the libraries is spelled like
    /// A name that the match has defined as the value, which is a constructor's or a record with a private field, or a projection of a name, where the projection has this value: a term as for
    /// A native extension as a datum of a message, by the name that it gives itself. It is no item of the language: it has no whole name, and the name is written as it is.
    /// A number that no context with other entries or another branch has, among those built from one context, for as long as the second part is held: whatever changes `k` makes a step ([`Lin`]).
    /// A piece of the author's text that was kept, on one line and perhaps abridged, when something was made of it: the term that a metavariable stands in for, the words of a
    /// A projection of a variable that the compiler of matches has opened, `a.left`: a term of the context of that many binders. The value is the component that the opening made.
    /// A record's label as a datum of a message ([`crate::names::label`]).
    /// A recursive call, as the elaborator read it: the variable that stands for the function, applied to what the call writes. The value is what the compiler of matches served for it: an
    /// A refusal that compares two values or two types, with [`Self::holed_among_these`] of the terms behind its printed sides: a definition that does not
    /// A refusal's side may compute to a call with an argument that nothing tells, `od _ xs` of `ev u (cons x xs)`. The printer fills that blank from [`ContextNames::variables`], which gets
    /// A side that has a hole or `?N`, which no later task can evaluate, is not normalized: its term is kept as it is, for `session/words/asked.rs` to
    /// a step met a context shape no builder produces (see `apply`): name from the facts alone
    /// A subterm's own source text as its tokens joined by single spaces (comments and line
    /// A surface binder the kernel context must not see: referring to it is an error.
    /// A surface binder, written `name`, that denotes a variable ALREADY in the kernel context (a
    /// A term kept at `depth` ≤ this context's, printed by the names a goal here would use (the
    /// A term of this context printed by the names a goal here would use ([`Self::render`]):
    /// A term printed with the names in scope in `cx` and the declaration's level names (and
    /// a term that is printed about the declaration would write the item ([`Self::said_of`]). That lists a read of how the header lets the item be written. A refusal that only waits
    /// A text under `bound` binders of the closure `of`: a variable from further out is what it stands for.
    /// A value printed in `cx`, level parameters by name, the index unifier's toolkit computed
    /// A variable as a datum of a message, by the name `shown` that the message's terms show it by.
    /// A variable of that type is put for each such value, and the term is evaluated and read back, which tells each place's type. The variable computes nothing, so two types that are
    /// above all: each is replaced by the head of its body, past the λs of its parameters (with a typed one's annotation) and the arguments of an application, with no
    /// above or that a `use` line brings ([`seen::Seen::names_a_part_of_an_operator`]), and one whose hint would be read as a section of an operator that is an item. (`here` is in
    /// Adds [`Self::not_in_scope`] to a refusal whose terms were shown one by one in `cx`, after what was found. `unnamed`: the variables that those prints have shown and the text cannot
    /// Adds [`Self::of_a_form`]'s clause to a refusal in `cx`, if its terms show such a constant and it does not say so yet, and asks for what the constant waits for.
    /// Adds `names` to [`WrittenAtALeaf`]'s `defined`. `covered_by`: the clause, if this leaf is one of the cases that it covers.
    /// Adds `note` by [`Note::joins`].
    /// Adds those of `more` that are not yet told of by their names: what only a later print of the message shows is told of with what the sides show, each once.
    /// after all when a shown type, value, assumption or the goal mentions it, rather than let a
    /// All of it, for prints that are made when the store is not at hand.
    /// ALL of them get an entry here. The session makes notes of those that the declaration's report
    /// alone, with no face assumed since.
    /// An entry of [`Self::waiting`] for each term of this declaration that waits for its type, and, if the
    /// An implicit binder of a signature as a datum of a message, with its brackets.
    /// An item as a datum of a message, named AS THE AUTHOR WROTE IT at `t`; `whole`: its whole name, where antt knows which item is meant.
    /// An item as a datum of a message, named BARE, by the last part `bare` of its name, as a sentence names a constructor of a type that it has just named, or a type that is
    /// An item as a datum of a message, named by `written`, which is as a text writes it already, escapes and all (`Elab::constructor_as_written`); `whole`: its whole name, where
    /// and every level's name) and `unnamed_hyps`. The two are read back in the order given, before either is printed; printing
    /// and level arguments
    /// and level metavariables whose names occur in `printed`, so that a legend explains what the
    /// and marks the cut (`Printer::with_output_cap`), so a huge term is never printed whole.
    /// and one trial run would unfold them all at once.
    /// and that are not already listed, in the order the level prints them.
    /// and to no other leaf's. (What an enclosing leaf has found so far holds here too.)
    /// and type can be taken for it, and the count is then too high. What is shown is the call at THAT variable, for which the served term at it stands as well ([`WrittenNow`]),
    /// and what the text writes is shown as far as `asked` has read it ([`Elab::what_the_text_writes`]).
    /// antt knows which item is meant.
    /// any of them is elaborated.
    /// any that only the term as printed shows, such as an earlier case's hole read back) and the
    /// appended to them.
    /// Appends each metavariable of `more` not already listed, in `more`'s order.
    /// Appends the level metavariables still open in what the listed SOLVED ones were solved to:
    /// Appends the unsolved level metavariables that `l` shows once solved ones are substituted
    /// Appends the unsolved metavariables and level metavariables of `t` not already listed, in
    /// are their solutions by then), which costs no step beyond `show_tm`'s own.
    /// argument of `ty` where that is a parameter.
    /// argument {ℓ} of `f` (introduced at 3:9)"; of one solved to a compound level, "`?ℓ1` (since
    /// ASSIGNMENT OF NAMES ([`Cx::show_terms_naming`]). Printed one by one, a name that only one of them shows (an item that the
    /// away where that leaves a smaller term ([`tidy::tidy`]).
    /// back and tidied for it (before [`Elab::show_tm`]'s rewrites, in the term's child order; then
    /// back where it was assumed, with that depth, printed with the goal by the goal's names
    /// back, say): a kernel slot and nothing kept of a surface slot.
    /// be bound at an undetermined type calls this after it has elaborated the binder's scope. A `_` is such a token too. The type names the `let`s above the binder alone.
    /// before it, which bind nothing. `None`: a piece is too large to write out. It names those of `lets` below the level `below` that a goal at the place would name ([`Cx::lets_to_show`]).
    /// before its own sentence ([`NfSide`]). `sides`: each side's label and quoted text. `printed`: the
    /// begins, `3:9`; another front end can write a place of its user's file.
    /// being declared; `whole`: its whole name, where it has one yet.
    /// binder `{x : A}` may stand (spec §4.11); filled by [`Elab::skeleton`]
    /// binder's type is recorded like any other's.
    /// binders pushed past the last step to reach the context's depth (a context begun over a
    /// binders that a match has superseded (a matched variable now standing as its
    /// binders the lineage does not cover only.
    /// binds anew somewhere is none while the group is checked: `Admit::rebinds`.) Any other is whole ([`Self::whole_name_said`]), or, where no path
    /// body cannot name — take no name here either unless `t` mentions them or one inside them, so a message and
    /// bound): a surface slot for level `lvl`, no kernel binder.
    /// boundary refusal says what such a name is: the user never wrote it)
    /// bounds an evaluation but the task's limit, past which the declaration shows no types.
    /// breaks gone), with the brackets around its first and last parts and its `do` blocks whole — for quoting what the user
    /// Bring the names to context `cx`: undo the steps `cx` does not descend from, replay the
    /// Brings [`Elab::bodies_read`] up to date. Called where something is about to be shown.
    /// brings is written in the best way that the header gives and that no `where`-bound function hides. (A way whose first name the group's text
    /// Build a kernel term, remembering the surface span it came from.
    /// but denoting nothing the body can name or needs to see; and what else is told of the entries by their levels, `simp`'s order among it
    /// by the declaration's shape — the test derived.rs applies when it decides what to generate:
    /// by, so what the text at the place writes is shown as it writes it, and the refusal says which of the variables shown are out of scope there, as the
    /// call can read as a tree of any size: this reading has a grant of its own ([`Self::through_grant`]), past which the type is read again with the calls left folded.
    /// called `shown` — the signature's name for the position — so that goals list it by a name
    /// caller's own limit, and in no case less than the display's cap.
    /// can be written at a place whose context is `cx` (with no `cx`: by none that the group binds anywhere), and by no `where`-bound function.
    /// Cancels the computing of each side that `as_quoted` marks, which then stays as quoted. Call it right after [`Elab::compute_sides_later`], which records both sides or none.
    /// cannot be shown ([`NfJob`]). An empty reason means the
    /// cannot name: `λ _. t` at a path binds a dimension that the face of a refusal speaks of, `x = 0`. `shown_in`: the context in which the refusal
    /// cap, since past it the type is read again. And less once some hovers of the declaration have lost that, as for the lines of a goal's context ([`LINE_GRANTS`]): a proof may
    /// clause's pattern variable standing for a field or argument the eliminator's method
    /// comments kept.
    /// compute may be all that keeps them apart. Only the `_capped` prints fill `printed`, and a side too large to show is not in it. `values`: the two sides, which
    /// constant of an `unfold … in` as [`unfold::HeldByLets`] says. It stands over those variables and then the `let`s that it names, whose names come with it. `written`: which of the variables the text
    /// constraints"): definite mismatches found after the comparison that postponed them had
    /// constructor, an entry re-bound by a motive or by an index equation's eliminator, an
    /// context that has a step beneath such a name has the name too.
    /// context's facts alone: `scan` their surface names (a context begun over binders that have
    /// context, the one outside the branch; printed with the goals under it).
    /// counts no step. `ty`: the type of the two, if they are terms and the caller has it ([`read_back_to_show_at`]).
    /// dead in one branch is usually live in another, and some text is elaborated more than once
    /// decided `_` whose values it shows. Finding those costs a second counted read-back, made
    /// declaration (`Copier::hidden_by`): also in a clause that the function does not reach, where nothing hides
    /// declaration has goals, for each that did: a goal is printed when its hole is met, so it can show
    /// declaration would write it. An item of the module being checked is bare, unless the group binds a variable of that name somewhere. An item that the header
    /// declaration's end, in its own context, where such a variable still stands: it is named as the text names it ([`is_a_variable_of`] knows it there).
    /// declaration. So it holds also in the run that records nothing else, which is made where recording the types met a limit
    /// declared record that stands at its head as it is has fields: nothing is unfolded, and a record type with no name shows its own.
    /// deep ([`Self::read_where_names`]). An item of the module that is so spelled is printed whole throughout the
    /// definition through another one, and further in than its head, `suc (g m)` with `g m = unW (wr m)`.
    /// definitions with holes, in the order of the elaborator's own refusals. `asker`: what a tactic that quotes the kernel adds ([`Asker`]); with the words come its terms,
    /// dimension gives way to the text's `x`.
    /// Display names for this context: its lineage replayed into a fresh [`LiveNames`] (the
    /// display's: of each term, how many of `beneath` it stands under. With them the names, of the context's variables and then of `beneath`. Every variable gets its name, as
    /// display. So a limit on steps, toil or bytes that is met here costs words and the group's record, and holds the module's file to that limit; it costs no verdict.
    /// does not name ([`Self::not_in_scope`]).
    /// does: the session then elaborates the declaration again without recording.
    /// does: then such a type has its job too.
    /// Each binder of the text that is in scope and has an entry, with that entry's level.
    /// each metavariable that was pruned, with the one whose scope forced it; none for an intersection
    /// each name, with the labels that lead from the value to its field
    /// Each of [`AmbientShared::opaque_fns`] as a [`FunctionInHand`].
    /// each proposition symbol that the text has asked for, with the definition that it named for it and the place of that name
    /// each side's `words()`: nothing checks it.
    /// Each value, and each call, is read back at the place if it was noted there or further out, and else where it was noted.
    /// each with how many variables the context in which it was noted shares with the place's
    /// Either is in brackets if it is spelled like a part of an operator. It is made when a message is worded, and not with the origin, which is made for every argument
    /// elaboration is over: fill in the metavariables solved since each hole was recorded (one
    /// elaborator's own refusals do. Without the context they have their binders' names: the text's `x` could be shown `x'`, and a variable that it
    /// elsewhere, and `cx` says nothing of its terms.
    /// Empty if there is none.
    /// Empty where those are more than [`TRIED_AT_MOST`]: a list of every lemma of a long proof points at nothing,
    /// equal with it are equal with the value too.
    /// equation already used), still in the kernel context, which nothing is ever removed from,
    /// Every entry below this level was in a context with such a note. 0 if there has been no note since the last `Kernel` step, which may have replaced any entry.
    /// every pair as values, read back now, which counts steps; then those of `built`
    /// failure's values). The level metavariables it lists are those the text shows by their own
    /// false of the list that a context has outside every match
    /// filled in. `past_the_bound`: whether a tree that is past the rule's bound is gone into; not a line's value. `None`: `t` is printed as it is. For the very end of the task, as
    /// filling in, or a warning, or what [`Self::finish`] says.
    /// finished ([`Deciding::Finished`]) as it stood.
    /// first 240 bytes are looked at, whatever the length of the span. An application's span ends
    /// folded (`Shown.glued`; the unfolded normal form is not read back: unbounded, it could cost
    /// for [`Elab::as_a_hover_writes`], if the hover showed a metavariable
    /// For a caller that has just seen that nothing of the task, or of this context, is open. No solution is taken back, so the types and values of this context's entries hold nothing open from now on.
    /// For a refusal that says in its own words what [`Self::unnamed_hyps`] are: the clause on variables leaves them out.
    /// For a text the printer cut ([`antt_text::print::CUT_MARKER`]): keeps only the metavariables
    /// for all.
    /// for each hole, by its place: the binders in scope
    /// For each of `symbols`, the first definition that the text named to have it assumed, each once. It is spelled as the text spelled it, since another
    /// for each row of [`crate::elab::Spent::own_work`], its blank
    /// for each text printed under a message's cap, its term and the names that the print gave
    /// for it to compute in the branch `at`.
    /// For the end of the task, when the declaration's result is settled: a resource limit met here is handed back and not
    /// For the record of a goal whose context has the environment `env`.
    /// For the terms that are filled in when the declaration ends. `cx`: the context of the place.
    /// For values that a refusal shows in a context with the environment `env`.
    /// from the words ([`crate::report::Waits`]): where there is one, the session makes a second note,
    /// from, so that a metavariable that has been solved since the call was read stands solved in `t`, in the value and in what is written for it. That read-back counts steps. A value that is too large to write out is left as it is.
    /// function's name, which guards the questions that are asked in another context.
    /// functions whose name is an ordinary variable while their clauses' bodies are read: [`OpaqueFn`]
    /// functions. Only a binder that can be written at the place by a name of the module's own, of the header's, of the prelude's or of `here` shows it; one that
    /// gathered, the context notes its binders' names for [`Cx::writable_at_levels`].
    /// generated definitions were REFUSED when it was declared (that declaration's own error says
    /// got it as a hint, like a `_` under a Π, is primed, and so is one that the signature names and the clause does not write. So is one whose hint is a
    /// group. Inside its declaration such a name hides a library of its spelling (a constructor's from its own type
    /// has a written type by that text, which it reads off the concrete syntax. A print is of a tree that has none, so there such a
    /// has been made. An admitted declaration has none. A place that a sentence speaks of is kept apart
    /// has met, or stop at a bound of its own.
    /// has the names, and the calls as written, that a goal would have there.
    /// has where it is declared, with its mark. It lists a read of the member's row.
    /// have thousands of hovers over one such call. `None`, so that no call is read through any more, once a call of the declaration has been dear to compute: nothing
    /// head, the arguments that the kernel has forced are gone through again). A head that the failed comparison has forced already is
    /// header brings) was kept from the context's variables in that one alone, and one name stood for two variables.
    /// here. A checked file's or an entry's groups are refused for that before they are elaborated,
    /// hidden ones, anonymous ones, definitions the body cannot name — take no name unless `t`
    /// hides `x`.
    /// Hold the names with no entry that `cx` binds at or below the depth reached so far. None comes late: every binder of a data declaration has a step, and a
    /// holds the live names' print to. (The cap is the hover's own. `t` is a graph, and what a short text leaves out of it can be a tree of any size:
    /// holes' spines (see [`Display`]); earlier such marks stay.
    /// how a goal's context is displayed here ([`Self::displaying`]): kernel levels left out —
    /// how many checkpoints `scope` has been asked for
    /// how many hovers' types were too large to read back with calls read through; `u32::MAX` once one was dear to compute ([`Self::through_grant`])
    /// how many lines of their contexts this declaration's goals have found too large to write out at the whole grant ([`Cx::render`])
    /// how many of the first `lets` have kept their entries since [`Elab::note_the_arrows`] last set this
    /// How many of the leading parameters of `gl` a name that passes `passes` stands applied to, unwritten.
    /// How many variables, the outermost, the context in which the two were noted has in common with `cx`. `None` if it has more than [`MOST_BINDERS_LEFT_OPEN`] others.
    /// How the reader is to write the head of the application that an implicit argument or field was left out of, where antt says what to write:
    /// How the reader is to write the item `head` at its place. AS THE TEXT HAS IT THERE, if the text has it: that was read there, and meant this item. In operator form the name is
    /// how the terms that are shown have been tidied: what is read back is tidied the same way
    /// how this context was built, newest step first (`None`: empty, or built wholesale): what
    /// id; `None` for a surface binder with no kernel counterpart here
    /// If `d` is a sealed constant: its whole name, and whether this module may unfold it. It is read for a refusal alone.
    /// If `d` is a stuck constant that an `unfold … in` stands for (`x.@unfold-1`: [`unfold`]), of this declaration or of another: its whole name, and those of the definitions that must unfold
    /// if `info`'s types are printed whole ([`crate::session::CheckOptions::whole_types`]): their bounds
    /// If looking shows that `ty` is a record type: of each field a type whose head alone says something, or `None` if the text may not name the field. It is the declared type, or the
    /// If none is long, each term that asks for it ([`Printed::told_computed`]) stays, and what it computes to is told beside it.
    /// If one of `printed`, terms of `cx` or of a context that extends it, is longer than a line, records a job for each of the first few that `refusal` quotes, the long ones first and then, if one of those has a job, the short ones, so that all read alike: after the task the session shows them computed, if that is much shorter.
    /// If the sealed constant `c` is an `abbrev` with an `unfolding` line, and this module may unfold and can name all that it waits for in `cx`: those definitions, with their whole names.
    /// If the sealed constant `c` is one of several functions of an abstract `mutual` block: all of them; else none. Read off the name of the block's symbol.
    /// if the type may be read back ([`read_again`])
    /// If this module may not unfold the sealed constant `c`, declared as `declared_as`: the whole name of the module that declares it, as it is.
    /// implicit argument {A} of `f` (introduced at 3:9), `?ℓ0` is …" (metavariables, then level
    /// In a case that a name or `_` covers, the place of the nearest such clause. And the last eight names that a match has defined, in this leaf and those around it, each with its type and
    /// in a goal, also one that has none until something shows it: so one name is one variable throughout the message that quotes these. No step is counted.
    /// In a signature no trial runs, so the refusal names the definitions.
    /// in the frames of the recursions that call it.)
    /// in them the node that an origin names ([`Elab::item_to_write`]).
    /// induction hypothesis, or a component of the recursion's memo, at the arguments that the recursion carries. With it, the level of that variable.
    /// into the group's reads with its answer (crate::incr, `ReadKind::NameTaken`). So does the question whether the file's header brings the spelling
    /// is met applied to those variables ([`Elab::module_prefix_of`]). Set by the session.
    /// is printed there.
    /// Is the binder at `lvl` a definition — an entry whose environment slot holds something
    /// is what stands there, inside the declaration's task: that one declaration's internal error).
    /// is worded too, so admitted text can have that read.
    /// it computes nothing that stands behind a name that can be written. Such a call is not written once if it comes to a constructor, a record or a λ, so a small
    /// it is an `open` or `use` line
    /// It is for a goal or a message: it goes through every binder in scope.
    /// it is not at hand. (Out of line: it is for a refusal.)
    /// It reads values back. A limit that strikes in the evaluator cannot be caught and gone on from, so near the step limit `t` is left as it is.
    /// it settled in its scope, where they are read); then the name of every level of the context after the print. Reads the
    /// it was printed among them. A resource limit met here ends the recording run, as one met at a first printing
    /// its environment; a comparison's own context has none
    /// its first segment, as an item's whole name is ([`Self::whole_name_said`]).
    /// its innermost surface slot (§3.4), unless an inner surface binder has the same name
    /// its level metavariables' — `?ℓk`).
    /// its own is replaced by them. It reads values back, so near the step limit there are none.
    /// just before this call can.
    /// Keep in `sink`, which outlives the task and is cleared here, a copy of [`Elab::goals`]: a task that unwinds at a
    /// Keep in `sink`, which outlives the task and is cleared here, what [`Elab::rests_on`] notes. A refusal that the session makes of a task which
    /// Keep in `sink`, which outlives the task and is cleared here, what the task is deciding
    /// Keeps `e ⇐ expected` for a refusal within `e`, if `e` stands in a text and the host wants a part of `expected`. No step and no byte is counted.
    /// Keeps `term`, of which `print` was made under `names`, if a host wants heads: it is unfolded after the task if the declaration's refusal holds that very print. No step is counted.
    /// kept and costs next to nothing again. Any other forcing counts steps, and can meet a limit, as the printing of the two sides
    /// kept too: they are printed again as they are, only to hold the second printing to the first, which stays.)
    /// kernel's `under_cof` hands back).
    /// leads to its module, stated through a module that passes it on or in the mark.
    /// Leave a note of what the task is doing from here on (nothing when no sink is kept). It stays until replaced:
    /// leaves it there, and the refusal says what was being decided. It decides nothing but this: a refusal that was being
    /// level parameters). Lists an interface read.
    /// level. Follow it, once the list is final, by [`Self::note_solutions`].
    /// line goes if only a metavariable's arguments mentioned its binder and the solution does not, or if the metavariable is still open and
    /// lines are. `capped`: each may be of any size, and is printed no further than a message quotes
    /// listed line and each face's value is filled in, and its blanks are bound once ([`Self::bound_once`]).
    /// made when the task stopped ([`Elab::keep_comparison_in`]); `None`: not kept
    /// makes of a pattern's name whose own binder has gone (matches §20.7a). Written where `k` is wanted, it is `k`.
    /// makes of it, `6` for `lower (6 ∷ []) 7 7`, or the eliminator that it is stuck at. The printer would unfold such a call too, but on terms, where
    /// Makes the refusal at `at`: `finding` gets `ty` as it is shown and the labels of `tele`, the fields of the record type that `ty` computes to. Returns the refusal and the shown type.
    /// marked not in scope; a `let`-bound variable with its value as the context holds it,
    /// may not use). A binder with none — an argument this clause's pattern does not name, an
    /// may unfold are in the error as data too ([`error::Related::Abstract`]): what the refusal MAY wait on, for a trial run to try.
    /// may unfold. Empty when there is none.
    /// mention that definition: a computation has come to it. Of a definition with holes it says that. Empty otherwise. The error then holds the name as data too
    /// mentions them or one inside them, and then after everything else, so a message and the lines beside it agree.
    /// message quotes ([`crate::report::PRINT_CAP`]). [`Elab::two_types`] does the same for a mismatch's types. `ty`: the type of the two, if the caller has it
    /// Metavariables are judged when the task ends ([`Elab::finish_nf_jobs`], whose zonk is the
    /// mostly asked in that context or beneath it, where a level means what it means there. [`said_by_the_kernel`] takes a variable for the function only if it also has the
    /// name dangle; such a definition is shown by its value there, and has a line only where that would be too large.
    /// name is hidden, and the declaration lies inside `module _` blocks, where the whole path may mean another thing.
    /// name part of an operator that an `open` line brought, `*` under `◌*◌`, which would be read as the part, or of an operator that the file declares
    /// Name the binders up to level `depth` that no lineage step accounts for, from the
    /// name under [`meta::MetaCxt::level_names_as_solved`]: open ones, and any solved to a compound
    /// name), whose id is `id`: a kernel slot and a surface slot. THE RULE for this type: only a binder
    /// name, so it is not the call at another binder of that level, or at another term.
    /// name. It is said of those that the refusal shows, by name, and does not tell of yet.
    /// names a `let`, or was printed over fewer variables. No step is counted.
    /// Names each definition in `terms`, and each of `also`, that was admitted without its body, since it or its `mutual` block has holes. Under
    /// Names each of the sealed constants `met` that does not unfold in `cx`, with what to do about it; and those of them that this module
    /// Names each sealed constant that this declaration's text mentioned, that appears in `terms` and that does not unfold under `at`,
    /// Names over an empty context ([`Self::scope_under`]). With `steps`, the steps that the scope takes are
    /// names the item.
    /// names — all entries, the assumed cofibration, the boundary and
    /// nested action, a numeral's digits, a quoted text.
    /// no node: the compiler of matches.)
    /// No step is counted: the refusal may be caught, and the text admitted.
    /// node must be a closed leaf that the caller added for that place alone: the passes that make a term fit to show hand such a leaf back as it is.
    /// non-empty kernel context has binders no step accounts for); taken back before new steps
    /// normal form: what each level binds and the faces assumed, for the rebuild — or why it
    /// not held to it here: [`Pens::copy`].) `of`: the type that `t` is to be checked against, if it is. `cap`: as [`Self::show_term_placed`]'s.
    /// not named: the reason explains the metavariable it is about, and the two sides a message
    /// Note a question until the guard is dropped (nothing is noted when no sink is kept, nor while a finished refusal is noted:
    /// Notes a node, naming no `let` from the level `below` on.
    /// Notes for a later task that computes a print how the match has defined the name at `level` ([`NfSpec::opened`]). `definition`: its value, as a term over the levels below.
    /// Notes that the text writes `written` for `value` ([`Cx`]'s `written`). It costs the same whatever the two hold: it is done at every recursive call, and in a nest of calls each holds all
    /// Notes that the text writes `written`, a projection of a name of this context, for the variable `value` at `level`, which it cannot name. A goal then lists that variable only if
    /// Notes that the text writes `written`, the name at `level` or a projection of it, for `value` ([`WrittenAs::Whole`]).
    /// Notes the hypotheses that stand at this leaf, each of which is shown as the call whose value it is.
    /// now will erase it when dropped, so call this with none alive.
    /// of `v` are stuck on (`session/words/asked.rs`, `stuck_in`), and shows `v` computed, if that is much shorter than a long quote. Nothing is evaluated here but
    /// Of a call: what was served and the call, as the elaborator built them. A print of a term that it built, such as a `let`'s value, holds the first of these, and not the value read back.
    /// of a path constructor's case, the call that it is
    /// Of each of [`Elab::nf_jobs`], by its number: the kernel context in which its [`NfSpec::types`] are read when the task ends, and which of its [`NfSpec::opened`] are `let`s.
    /// Of each of `more`: its term and its print, or `None` where antt does not write it out.
    /// Of each of `nf_jobs` that is a goal's, by its number there: the place, if it lies in a leaf of a match, and what the text writes there once the declaration has been read
    /// Of each value, [`WrittenFor::head`]: a term that names none of these variables holds no such value. `None` if some value has none.
    /// Of the level metavariable `p`, as data of a message: its name as it is shown, and what decides it ([`Self::level_decided_by`]).
    /// of the subtype, whose base is shown
    /// of them are assumed, a mention of `c` is its body. Of a symbol, itself.
    /// on), though the module has no item of that name until the group is admitted. So throughout the declaration the library's items are printed behind `package.`
    /// on, by its whole name or, out of reach, as a term states it, if that is one that does not unfold in `cx`, with what to do about it. The text need not
    /// once, if both were printed in one context.
    /// one COUNTED cost beside [`types_named_by`]'s: a step per node of the type when any metavariable was solved). This walks
    /// one of those names.
    /// one per goal whose type was shown: how to compute its normal form after the task
    /// one: nothing; or its host asked for none, and its entry is empty), or it qualifies — and then its
    /// ones it adds, oldest first.
    /// ones: the first four, then how many more), then "the `_` at 19:20 was given its value when
    /// only once a comparison has solved a written `_` in the declaration.
    /// or an internal check of antt's failed. Noting one prints no type and takes no step
    /// or if one of them names a `let`, as a side that was too large to write out does.
    /// or refined one is described by what it came from, "a part of …".
    /// order in which they are shown ([`ContextNames::not_in_scope_in`])
    /// other definition that is not sealed unfolds.
    /// other than its own variable (dimension, cofibration and proof binders never are)?
    /// own definitions — is out of the body's reach.
    /// parameters are the leading entries of every context it is elaborated under, their level
    /// parameters the leading ones of `level_names`; a sibling declared under (a prefix of) them
    /// part, and for nothing else ([`crate::report::where_they_differ_further_on`]). Printing counts no step.
    /// Pass `mentioned` when the sentence's "it" is not `m` ("X is not yet determined — it mentions
    /// path case's prescribed boundary, and `goal` (a type here, if one is given) printed by the
    /// Per kernel level of this context: what was elaborated for the entry, if a rule defined it from text and this context's steps
    /// Per kernel level, `false` at the induction-hypothesis entries no name denotes (see
    /// Per kernel level, the name the body here can WRITE that binder by, if any: the name of
    /// postponed constraints that FAILED when a later solution re-ran them (spec §5.3 "Blocked
    /// print that names an induction hypothesis, or the recursion's memo, cannot be read back. Both the value and what is written for it are read back NOW, by the read-back that `t` came
    /// printed ([`Self::reads_bare`]). With `sizes`, `t` is handed back as it is where the result may be larger than [`SHOWN_STEPS`] nodes.
    /// printed by the same names, and the names of its binders.
    /// printed is printed again with what has been solved since filled in, as a goal's type is
    /// printed: `Q.T.Below` for what is derived for `T`, `Z.K.x` under `use lib as Z`.
    /// Prints a formula that [`Self::read_back_a_formula`] has read back in `cx`, and also returns the variables that the formula shows and that the source
    /// prints can show others.
    /// procedure hover keeps live, so a binder reads alike in a goal, a message and a hover),
    /// put together from the parts that are written, `◌⊗◌` for `x ⊗ y`. The origin says which node names the item, so nothing is searched for.
    /// Puts `first`, the variables that something printed before these terms shows and that the source cannot name, before those of these terms. One that both show is listed
    /// Puts in front of a tactic's refusal the definitions that stand by their signatures and whose bodies the declaration's check has asked for. No step is counted.
    /// raised, so it costs what was to be filled in and not the declaration.
    /// reach back to it.
    /// read back in `cx`. It is an [`NfSide`] that stands alone: after the task the session looks for the abstract definitions that parts
    /// read back twice
    /// reader can see. `level_name` gives a level metavariable's printed name.
    /// reader takes its first name for, hides each such spelling or its first segment ([`Self::said_in`]'s test).
    /// reads after the sort's name ("`Y` …"), with which case it is. Two families, told apart
    /// reads grows between the two. It is not weighed against the folded form: a text that comes out long is cut, and says so ([`Info::cut`]), which is no ground to write `‹private m.f›` for
    /// reason after it in brackets, since readers cut long lines.
    /// Record `words` for what stands at `at`, which has no type to print: a sort that lies in no universe, a tactic's account of its call. `run`: [`Info::run`].
    /// record reads the copy.
    /// Record that the projection `.f` whose label is the token `label` names field `k` of `record`, for the editor
    /// Record, for hover at the token `tok` that binds a variable of `cx`, the variable's type as `cx` has it: what a
    /// Records a job for each of `printed` that is a part of the goal which the refusal at `at` leaves, or stands around one ([`Printed::a_part`]). No step is counted.
    /// Records a job for the refusal at `at`, which says that a search of the type `v` has found nothing and quotes `v` as `quoted`. `t`: `v`
    /// Records jobs that, after the task, put what the two sides of the refusal at `at` compute to
    /// Records nothing if `printed` is not two terms,
    /// Records that this declaration's text mentions the sealed constant `c`, for [`Elab::shut_here`].
    /// Records the job that computes `t : ty`, which stands at `at`, if that may be the term whose normal form is asked for. It is recorded as a goal is, so that it
    /// records' cap, with what they show. While it runs the failure is noted ([`FailedTypes`]), so that a limit met here leaves the
    /// refined metavariable is decided where the one it came from is. For a term that waits for its type: what it waits for, and what decides that.
    /// refusal its kind and place.
    /// refusals are told, what they left here is put back, the later ones' marked
    /// remarks that are not errors, reported with the declaration
    /// Remember that `written` was passed over on this visit, in `cx`, because the cofibration `phi` it
    /// resource limit leaves there the goals of the holes that it had met, and they are shown beside the refusal.
    /// result can be printed ([`Self::reads_bare`]). Otherwise the text printed from `t` stays; so it does where the result may be larger
    /// returned, reported at the horizon at each constraint's own site
    /// Runs `look` and returns its answer, then restores `came_through`, which `look` may set.
    /// same names — so that a binder the context lists as `xs` is `xs` in the goal too.
    /// Says of the two sides that [`Elab::compute_sides_later`] has just recorded that no comparison found them to differ
    /// Says of the two sides that [`Elab::compute_sides_later`] has just recorded what they are, as data ([`NfSide::as_data`]). That call must have been given `compared.words()` and
    /// Says what this elaboration gathers beside its result, before anything is elaborated.
    /// sealed constants that this declaration's text has mentioned so far. Those of them that do not unfold here and that this module
    /// second reading goes without it. `Err`: what the first reading had when its steps were spent ([`read_back_as_far_as_it_goes`]).
    /// Set by the session.
    /// Sets [`Self::where_names`] and [`Self::where_arenas`] from the clauses of the functions that this elaborator is for. To be called before
    /// show the value as `t`, the term written, not as the environment holds it. `ty_tm`: the term elaborated for `A`, if it is written.
    /// shown (and those their solutions name): the reader sees a value they did not write
    /// shows and drops the rest (`notes_on_what_is_shown` in `crate::session`), when every string of it
    /// shows at most what a message quotes of a type: the display's cap, [`crate::report::PRINT_CAP`]. For a program
    /// shows its terms, which is `cx`, on a face or not, or `cx` under further binders. The formula's variables are named as `shown_in` names them: in `λ _ x. suc x` the
    /// signature's name — what a `Head::Where` denotes in the text that is being read
    /// since: `deeper` is what each level of that context binds. `None`: they stand over `cx` itself. (With one side:
    /// so an address is one node for as long as it is in the map)
    /// so it is in a tactic's reach.
    /// solved by the application the hole stands in, a moment later, counts), and turn a job
    /// solved to `?ℓ0 + 1`) is …"), and the same as one of the error's places.
    /// something shown still mentions it.
    /// source text passed over because the cofibration it stands under could not hold on SOME
    /// spelled like its first segment, as in a term that is printed here ([`seen::Seen::hides_a_library`]). The question is listed as read.
    /// stands under cannot hold there.
    /// substitution, for a few links. Each link lists a read of that body. Not seen: a type that a computation has to produce; an abbreviation
    /// Such a one hides a text that a reader takes for it, or whose first segment a reader does.
    /// such value: a name may be written for it if that term has the blank's type. Of two names of one value the first counts; `nearest_first` says which end of the list comes first.
    /// surface: a binder there counts for more than words. Only words read it.
    /// Take `step`; for a printing, say which. `seen` and `here` are those of [`LiveNames::new`].
    /// Takes what is to be computed after the task for the words of `refusal`: [`Elab::side_jobs`] if they were made for it, and the jobs of those of [`Elab::last_prints`] that it holds. Beside
    /// term mentions (a hidden entry has a name only during a print that mentions it or one inside it; this print keeps the names
    /// term of this context that the caller has unified with `ty`; the second check of dropped text binds the entry at it
    /// term shows, in its child order: read off the term as it is printed (solved metavariables
    /// terms only; no step is counted.
    /// Terms that stand in this context or beneath `beneath`, binders that no text writes (each by its binder's name, with its kind), all shown by ONE assignment of names, the
    /// text about it writes such a field by its name, unless the line was refused. With them, the operators of the blocks around it.
    /// text cannot come to a limit by it. A data type at sight is seen ([`at_sight`]). So is one behind definitions that have a body, an `abbrev`
    /// than [`SHOWN_STEPS`] nodes (`sizes`: [`meta::MetaCxt::zonked_size`]'s). A term that holds no metavariable costs no step.
    /// that can carry the legend). `ty`: the type of `v`, if it is a term and the caller has it ([`read_back_to_show_at`]).
    /// that is left out. `None`: the kernel has no such item; or antt knows no text of this file that names it; or the head stands in no text, is an item of this module whose bare
    /// that means something; only `written` counts for what the body can write. `annotated`: the binder's written type as elaborated, a
    /// that stand inside it.
    /// that text can name ([`BinderId::nameable`]) is told to the display as one that the body can
    /// that the task's steps count, [`Self::finish_nf_jobs`], so a limit met here costs a goal's context its
    /// that was bound with no binder of the text's ([`Self::bind_hidden`]), and for a binder that stands in no text. And the place that [`Self::passing_over`] was told.
    /// the `let`s here that hold the constant of an `unfold … in`
    /// The `let`s that hold a stuck constant by then. (The goal's jobs are fixed, and do not know the value of a `let` that only the filled term names.)
    /// the `module _` block whose parameters are being read, with its place among those around
    /// the `module _` blocks the declaration being elaborated stands in (spec §4.12): their
    /// The `n`-th of [`Elab::printed_early`] has just been printed by these names.
    /// the `open` lines of the `where` blocks that have been read, for the goals of the holes in their clauses
    /// the `where`-bound functions lifted so far (spec §4.12; `lift.rs`), by the token of their
    /// the arenas of those functions' texts
    /// The author's own text at `at`, on one line, as a datum of a message: `None` inside for what a host built, which stands in no text. ([`Self::quoted`], for whoever has a span and
    /// The best of the texts that stand for the kernel item `name` in this module ([`antt_text::show::Home::texts`]) that is hidden by no variable which
    /// the binders a goal would leave nameless — hidden ones, anonymous ones, definitions the
    /// the binders in scope there
    /// the binders with no entry whose names `scope` holds ([`Display`]'s `no_entry`), oldest first: each with `applied.len()` when it was held, and the checkpoint before it
    /// the body, `λ y. g n y`, that does not stand where something is shown ([`WrittenFor::shares`]).
    /// The bound at which a hover's type stops, in bytes, and whose bound it is. A hover that a person reads
    /// The call of a definition whose name no text of this module can write ([`seen::Seen::is_written_nowhere_here`]) is read through: what is written is what the evaluator
    /// the calls among `noted`, of all the leaves of the task
    /// the calls as the elaborator built them, with the solutions of now: no step is counted
    /// the checks that wait around here
    /// The clause a refusal quotes about `shown`, empty if it lists nothing: " — here `?0` is the
    /// The clause on the open levels that `said`, the words of `e`, show. The kernel takes such a level for a fixed one.
    /// the clause whose block it stands in, with the block
    /// the clauses assumed on the way here (a goal under `i = 0` says so): each cofibration read
    /// The context in which the two were noted. The list is shared by all the contexts of a leaf, and a call can stand under a binder of
    /// The context levels of the induction hypotheses no pattern has named (see [`Display`]).
    /// The context stays as recorded at a resource limit, and if `goal`, filled in from the type before it was tidied, names a binder with no line.
    /// The context that a declaration's elaboration begins with, over the kernel's `k`. Call it after [`Elab::gather`]: if fillings are
    /// the context's variables: [`Elab::compute_sides_later`] starts from these, so that no term is
    /// The context, told that a `_` in a pattern of the text, at the place given, passes over the variable at each of these levels. It is kept in the display, not in the
    /// The context, told whose induction hypothesis the variable at each of these levels is: its field's name, or none for the record of hypotheses. `nameable`: a pattern can name a field's here. For display alone.
    /// the contexts of one leaf of a match ([`Self::at_a_leaf`]), which grows as the leaf's body is read. For display alone.
    /// the copy of a clause that the text being read stands in; 0: none
    /// The data type, the constructor's name if it is only near (asked only if `or_near`), and the constructor.
    /// the declaration group's term arena
    /// the declaration its step budget — s7 §7.2 "As built") except the index unifier's toolkit,
    /// the declaration or group in hand is read as a sketch, for a hole in a `where` block or a sibling's text too
    /// the declaration's level parameter names, outermost (enclosing modules') first
    /// The definition of which `ty` is a call, if its body leads to a record type, declared or not. Bodies are read under λs, `let`s and arguments, from one definition on to the next.
    /// the definitions that head patterns of this declaration: what a clause has matched is shown as their call
    /// the display names and the `let`s of the last context a hover type was recorded in, kept live
    /// The edit that decides `open`, for a sentence that has mentioned it.
    /// The edit that decides the level metavariable `p`.
    /// The edit that decides the unsolved metavariable `m` ([`Elab::undetermined_as_data`]).
    /// The end of every kind of declaration's task, when its result is settled; `refusal`: the error that ends it. What is left serves the words, and some of it goes by answers of the
    /// The entry at `level` is a tuple that a `let` takes apart.
    /// The entry of [`AmbientShared::opaque_fns`] for the function whose name's token is `tok`, if it is one now.
    /// The entry of `in_private` for `level`, sought as [`Self::names`] seeks.
    /// The entry of `parts` for `level`, sought as [`Self::names`] seeks.
    /// The error of a refusal that the kernel gave when it was asked in `cx` or beneath it. The variables of `cx` have the names that a goal there shows them
    /// The fields of `t : ty` that can be projected here, each with its type at `t`, and the declared record that they are of. `known`: `ty` is known to be a record type, and is computed to that. Else only a
    /// The first step of [`Self::finish_nf_jobs`]. `jobs`: [`Elab::nf_jobs`].
    /// the first thing that this run has asked for and that was not admitted ([`Elab::rests_on`])
    /// The formula `f` read back in `cx`, where its face is not assumed, for [`Self::show_formula_read_back`]: its term, or the words that stand for one that is not written out.
    /// The functions of this declaration that stood as variables while their clauses were compiled ([`AmbientShared::opaque_fns`]), and do so no more. A comparison that waited is told at the
    /// the goal by ONE assignment of display names, in which the binders the body can write keep
    /// The goal record of this context: one entry per binder, outermost first but behind those that its type
    /// the group is `unfoldable`
    /// the group that is being told, or the tactic's call, stands in an `abbrev`
    /// the group's key.)
    /// the group's own names are taken by the group itself
    /// The head of the application that an implicit argument or field was left out of, if the text has it. A description names any other head as it was declared.
    /// The head of the body of `d`, through further definitions, as [`Self::data_type_seen`] looks for it.
    /// the hypotheses of the functions by clauses in whose leaves this one lies, the innermost first
    /// the hypotheses that were noted where all the variables stand at the place
    /// The innermost few variables that the text binds as `_` and by no name, the outermost first, each with [`Self::blank_that_binds`].
    /// The innermost surface name (other than `_`) written for level `lvl`, by a scan — for
    /// The item of the whole name `whole`, if antt knows which is meant, spelled `spelled`: with the module that declares it ([`seen::Seen::module_of`]).
    /// The item or constructor that heads `ty`, a type or a part of one, as it stands, and those of its arguments that the host wants, each with its place. Nothing is computed, and no read is noted: `ty`
    /// the item. So the list is the same whenever a text is printed, or printed again
    /// The job that computes `part`, a value in `cx`, for what stands at `at`. The last argument: [`error::PartOfTheGoal`]'s first three fields.
    /// The job that shows `printed`, which the refusal at `at` quotes, computed. It is a term of `cx`, or beneath binders that a tactic has opened there. None for a term that holds something open,
    /// The jobs that tell a refusal at `at` the wanted parts of the innermost of `goals` around it. A part with wanted parts of
    /// The kernel context of each hover's type that is printed again when the declaration ends ([`Elab::fill_in_hover_types`]), by its number in
    /// The kernel index and type of surface variable `ix`, or `None` for a phantom.
    /// The kernel index of surface variable `ix`, or `None` for a phantom.
    /// the kernel level and written name of each surface local (and, for a `let`, the term
    /// the kernel names wins)
    /// the last few prints of [`Elab::shown`], each with the job that shows it computed: taken up if the declaration's refusal holds that very print
    /// The last in-task step of the goals' normal-form jobs ([`NfJob`]), when the declaration's
    /// the level and the definition of each `let` that `applied` binds, lowest first
    /// The level and the entry of each written `let`, as [`meta::LiveLets::held`] gives them, by a pass over the context.
    /// the level below which `let`s were named, and how many moves their table had made ([`meta::LiveLets::moves`])
    /// The level from which no name is written for its value. A name's own line shows the value, through earlier names alone: two names of one value would each be shown as the other.
    /// The level of the variable at the head of the value, or of its first field if it is a record or a constructor's, if that shows without computing: of a call, the hypothesis.
    /// the level-parameter names it was made for (a context under other names starts over)
    /// the levels at which a binder was pushed whose type was a metavariable ([`crate::live_scope::LiveBinder::waits`]): few, and not kept in step with what has left
    /// The levels of what the `elim`s around match on.
    /// the lineage replayed so far, root first, each step with the checkpoint before it
    /// the lines beside it agree.
    /// the list entries, each with its arena's number, whose last reading was made a function of some fields of a blank
    /// the live display scope replays to name its binders ([`LiveNames`])
    /// the live names took are taken again, on a scope of their own ([`LiveStep`]), and each type is printed where
    /// the message names them when it says what became of those ([`Elab::level_place`]).
    /// The metavariable `m` as a datum of a message, described by its own origin ([`meta::Origin::describe`]) and not by what it came from.
    /// The metavariable `m`, which is not determined yet, as a datum of a message; `stands_for`: what it stands for.
    /// the metavariable of a term that has been let through since. The note that is made of it says what
    /// the name a listed hole is shown under, when it is not `?N` by its number: a named hole
    /// The name a message shows `m` under: `?` and the number that it is shown by (`?3`; `numbers`: [`meta::MetaCxt::numbers`]), or for a named hole shown
    /// The name at the head of the node `e`, or a part of it, written at `span`, for a record of its type.
    /// The name of a definition of this context that the text here can write and whose value is the variable at `level` itself, the innermost such: `n ≔ k`, which is what a match
    /// The name of the variable that stands for the function declared at `tok`: its own, or an item's whole name where a host's term would read its own as something else.
    /// The name that a pattern gives an induction hypothesis, `(xs → h)`: the variable at this level, which is defined as the value.
    /// The name that the author wrote at the token `tok`, as a datum of a message: a binder's, a label's, or that of the function being defined.
    /// The name that the text has at a node, given with its arena's number; in brackets if it is spelled like a part of an operator.
    /// The name that the token `tok` is, for a record of its type.
    /// The names at the place of the blank `e` that a match has defined (a case's value is one such), each with its level and its value; and `t`, a term over the telescope of `e`, with the name's type ascribed to each
    /// The names of `cx`'s binders, replayed from nothing.
    /// the names that `open` lines brought and that are in force where the declaration stands ([`crate::scope::Scoped::opened`]): a
    /// the names that a goal lists without a value: those among `noted` ([`WrittenAs::Name`]), at most one for each hypothesis that the leaf's patterns name, and those of [`Cx::holds_in_private`]
    /// The names that a host has put behind `name`, each whole: `x.old`.
    /// The names that the print gave the context's variables, under a cap or not. What the same message prints later goes by these, so that one name is one variable throughout it.
    /// the names through which a constructor's value is written, each with its own value ([`Cx::defines`])
    /// the names under which the text shows induction hypotheses that no pattern has named (a
    /// the nearest enclosing leaf that had found something when this one began: what it holds, holds here too
    /// the newest last
    /// The newest of what is noted here and at the enclosing leaves that `says_something`: at most `most`, of the newest `looked_at`.
    /// The node `e` as a whole, for a record of its type.
    /// The note of a type for which [`Self::read_back_for_a_hover`] gave `None`. The row holds words and no type, whole, as [`Self::note_words`] leaves them.
    /// The one of `binders` that would take `label` in the other brackets, if none takes it as it is.
    /// the one they were made for. Last, the hover types are filled in ([`Self::fill_in_hover_types`]).
    /// The operator of a `do` block, the value of an `open` line and what a plug-in or a host built stand in no text ([`Ast::stands_in_no_text`]). Such a head is written as
    /// the other arenas that this elaboration has been in ([`Elab::in_arena`]): those of the members of a `mutual` block. A message that is worded when the block ends finds
    /// the pairs of [`TypeTold::ByThePlace`], which `read` does not hold, each with the value's type
    /// The pairs of [`TypeTold::ByThePlace`], worked out once. A value's type is that of its name, or of the field that the projections reach.
    /// The parts `A`, `ψ`, `u` of the sealed constant `c`'s type `A [ψ ↦ u]`, as the kernel holds them (over `c`'s own
    /// The place `at` of this text, to be a part of a message. A reader of antt's own words sees the line and the column where it
    /// The place at which a hover's type is printed: the declaration's, with the bodies that its run has read. A hover's type may be printed twice, and what the telling
    /// The place of the token that begins at `at`, in a text that antt's lexer has read. It is cheap enough for a refusal that may be caught.
    /// the place's environment, if the terms are values of the place that were read back there: then [`WrittenAs::Whole`] is put
    /// The places of names that are arguments with no brackets, as `length` in `map length xs`.
    /// the positions of the type of each `elim [ … ]` with no scrutinee whose type has an implicit one, for a refusal's hint
    /// The print of [`Self::shown`], of which nothing is kept, and the term that is shown, if one is. (For a tactic, which has a rule of its own for long terms.)
    /// The printer and the copier for a hover's type, which stop at `cap` bytes. `shared`: the type has [`shared_parts`]' `let`s.
    /// the printer leaves the binder out of its arguments. None comes, since a solution is closed.
    /// The proposition symbols in the `ψ` of the sealed constant `c`'s type `A [ψ ↦ u]`, in the order written: where all
    /// the proposition symbols that the declaration's body stands under, those of its `unfolding` line ([`Elab::under_symbols`] sets it): empty
    /// The refusal of `label`, if [`Self::fits_in_other_brackets`] finds a binder. `binds`: the label is a pattern's or a λ's.
    /// The refusal of a call that went without `open`, which was left out outside it, begins by saying what to write, and where. `named`: it has the edit already.
    /// The refusal of the finding that `finding` makes around which metavariable `m` is and what decides it. It is about `m`, and carries the place where `m` was introduced.
    /// The refusal of what needs `name`, a declaration that was not admitted ([`ElabError::depends_on`]).
    /// The refusal: `what`, at `span`, mentions `open`.
    /// the rest, which is larger and changes seldom: shared until written to
    /// the run is a trial, of which the status and the first refusal are asked
    /// The same at a private field, which no text can write: the projection is shown in a mark.
    /// the same for the terms of messages ([`Cx::by_live_names`]), with what they were made under
    /// the same names, each with what is written through it ([`WrittenAs::Whole`])
    /// The same with no brackets. To ask whether they are wanted records a read, which a description can do without.
    /// The scope asks `seen` whether a binder's name is taken for display (a global's exact name), and each such question goes
    /// the scope since
    /// The sealed constants in `terms` that `count` and do not unfold under `at`.
    /// the sealed constants that this declaration's text has mentioned ([`Elab::met_sealed`]), for a refusal's note
    /// the session's declarations, as this elaboration may ask about them
    /// the signature does not QUALIFY (a higher inductive type or one declared with
    /// The solver's reason ([`Elab::because`]), then what each of `metas` stands for
    /// The solver's reason as data, if it has one, with the places that it names, in the order in which it names them. (Out of line: it is for a refusal.)
    /// The solver's reason, for a refusal that has printed its two sides.
    /// The sort that the type `ty` is an application of, as far as LOOKING tells: nothing is computed, so no step or toil is spent, and an admitted
    /// the source closes them at once. Round brackets that it closes are opened likewise, `g x).0`.
    /// the source span of each term built, for locating a kernel rejection (the innermost term
    /// The source text at `at`, for a message that quotes it; "…" for the place of what a host built, which stands in no text.
    /// The source text at `site` for a sentence: as far as its first line break or 60 characters,
    /// The spelling by which a text can name the kernel item `name` at a place whose context is `cx`. `None` if it is neither declared in
    /// The step that bound each entry, if the context was built one binder at a time.
    /// the steps that [`Self::by_their_places`] has taken
    /// the steps that `scope` and those before it have taken, if they are kept (for the hover's live names)
    /// the steps that the types read for [`shown_as_variables::Hovered`] have cost so far
    /// The surface slot of the written variable bound by `id` (`None`: no such binder is in scope
    /// the terms are those of a goal's record
    /// The terms of the kernel's refusal `e`, which was asked in `cx` or beneath it, and the asker's own, all shown by ONE assignment of names, the display's
    /// The terms that were checked against a type of which a host wants a part, by their places: the context and the type of the last check ([`Elab::note_the_goal`]).
    /// the text at 19:32–19:35 was checked" for the first three of [`ShownMetas::decided`], etc. Last, the variables that it shows and the text
    /// The texts are counted all the same: `None` if the copy does not hold one for each listed node of `t`, or if `t` is too large to count them. With none listed, a large `t` is cut at [`crate::report::TERM_CAP`].
    /// the two jobs of the last refusal that asked for its sides to be computed, or none ([`Elab::compute_sides_later`]). Where several
    /// The two types of a `TypeMismatch` at `at`, each made ready to print as [`Elab::shown`] does (`decided` as there), to the goal
    /// The two types that [`Self::two_types`] gave as `sides`, with `shown`, printed once more and further, if the message's cap cut either, or they read alike and hold a fold: for the question where the two
    /// The two values that one refusal holds against each other, each made ready as [`Elab::shown`] does, and BOTH PRINTED BY ONE
    /// The type `A₀ → … → B`, `pieces` being `A₀`, …, `B`, values of the context `k`: each is read back there ([`Self::read_back_for_a_hover`]), and stands under the arrows
    /// The type AS DECLARED of the definition that a row stands for, sealed or not: of a sealed constant
    /// the type as it was printed: a term over `depth` binders
    /// the type at each resolved use of a name, for the editor
    /// the type once and looks at each binder's environment slot.
    /// the types that were recorded and are to be shown computed too, the last for each entry; and each entry's index in that list
    /// The unsolved metavariable `m` as a datum of a message: "?k (whose it is)".
    /// The unsolved metavariable `m`, for a message about a type that is `m`, with what decides it: "?1 (the implicit argument {B} of `omap`)" and "give it as `omap {B = …}`". A pruned, split or
    /// the value of the variable at this level
    /// the values that `ty` was read back from ([`Elab::read_back_the_arrows`]), if the text showed a metavariable
    /// the variables at private fields, each with its projection ([`Cx::holds_in_private`])
    /// the variables of [`NfSpec::types`]: their types have been read back already, so no step is counted. Left out: one that the text cannot name, one that a match has taken apart, and one
    /// the variables of the context that the printed terms show and that the source cannot name where the message stands, in the
    /// The variables of this context that stand for what a nested action `(← t)` of a `do` statement gave, each with the action's words.
    /// the variables that stand for their arguments: each binder, the definition, and the argument's place among all its arguments
    /// the variables that the text writes as a name or a projection of one, each with that term ([`Cx::is_written_as_a_part`])
    /// The very last step of the task: the goals' records are filled in whole ([`Self::record_anew`]). It comes after everything else
    /// The warning at `tok`, by what [`Self::constructor_spelled_like`] found.
    /// The whole name `name` of a kernel item, or a whole path that stands for one, as a sentence about this declaration states it: behind `package.` where something nearer than the libraries is
    /// The whole name of what the group declares at `t`.
    /// The words of [`Self::waits_on`] as they were made before it was converted (`Legend::of_checked`).
    /// The words of the nested action, if the variable at `lvl` stands for what one gave ([`Self::nested_actions`]).
    /// The words that ask for brackets, if a projection follows `site`.
    /// The written `let`s that a type or a value shown here may name: those that the text here can write (`writable`: [`Self::writable`]), so that
    /// the written names of ALL the `where`-bound functions of the declaration, or of the `mutual` group, however
    /// the written names of what this elaborator is for: the function, the record, the data type and its constructors, or those of the `mutual`
    /// the Π nodes of the declared signature's leading telescope — the only place an implicit
    /// their names as written and the others (told apart by primes where they would collide) are
    /// them) or not (a kernel swap's proof binders never do).
    /// then `…` if more follows. Under another front end it is that front end's text. Only the
    /// there (the data type that owns a constructor, the record type of a value). Where a variable that can be
    /// there): brings the copy that outlives the task up to it. Nothing when no copy is kept.
    /// These written binders over another kernel context (a branch of a cofibration split the
    /// this and dropped: the record's own may differ by a prime. That counts no step, and stops at the cap.
    /// This context inside a branch assuming the cofibration `clause` (read back in THIS
    /// This context with the binders at `hidden` left out of printed goal contexts, those at
    /// This context with the binders at `own` marked as left behind by what is made beneath (see [`Display`]); earlier marks stay.
    /// This context, as the context of a leaf of a match: what the text is found to write for a value, while the leaf's body is read, is told to the contexts that are made from this one,
    /// This context, before a match binds arguments that are called `names`: only a leaf knows which variables they are.
    /// This context, before it binds the argument that the signature in hand calls `name`.
    /// This context, come into `guest`, a term of the arena `tree`.
    /// This context, told that `names` are [`Claimed`].
    /// This context, told that the variable at `lvl` is the open place of a section.
    /// This context, where a print writes calls of the variable at `lvl`, a field of the record that is being declared, with the braces of `skeleton`.
    /// this declaration's metavariables (spec §5): holes' placeholders, `_`, omitted implicit
    /// This leaf and those around it, `most` in all.
    /// this module nor given a spelling by a `use` line, or if a variable that can be written there, a `where`-bound function, or something else that a
    /// This place, for a print that is made later. `None` outside the leaves of a match, where nothing is noted.
    /// those of `info` to be printed again when the declaration ends
    /// Those of `met` that stand by their signatures, by name, and whether the body of one was refused.
    /// those of them that the core has read
    /// through a hidden entry, that name (`?foo`).
    /// To be called when [`Elab::goals`] has changed from its entry `from` on (one was added or changed there, or the list was cut
    /// To read it back counts steps, and to print it counts none: so a refusal that prints its face twice reads it back once.
    /// two sides only the long prints count, and beside a tactic's own jobs none.
    /// two terms behind them. It evaluates nothing but the two values' heads (below).
    /// type is plainly its own normal form: nothing to show or say. `wide`: its text is too wide for a line, so it is to be laid out over lines, which the later task
    /// Types, values and the goal are shown as the elaborator holds them, definitions
    /// under the name that a message shows it by.
    /// under. At the place that may be unbound, or another item's. So the origin also says which item the head is and which node names it
    /// unless one of the two is defined ([`Self::its_defined_names_stand`]).
    /// unnamed hypothesis or constructor field, an implicit the body did not bind, the compiler's
    /// unwound at a limit then gives way to the note, as one that the task returns does.
    /// use of it there shows. A type is printed with the metavariables solved so far, so a caller whose binder can
    /// value and the projection that is shown for it.
    /// value as terms over the levels below it. Eight bounds the cost of a note.
    /// value or a type that is shared is written once, and the print shows the type as far as its cap goes. So whatever walks the term must remember the nodes that it
    /// visit — settled against `live`, since under a disjunction a face
    /// walk, with its context ([`NfSide::over`]). The other side is computed all the same if the two have different heads: `T (leb 3 2)` against `Unit {?ℓ}` is told as `Empty`.
    /// Warns of a pattern's variable at this data type, if its name calls for that.
    /// Warns of an unused variable of two characters or more that begins with a Latin capital, if every constructor of its type does too and one has no explicit field.
    /// way to the same definition may not have the right to unfold it; under an `as` name, or in another front end's text, as a sentence states it.
    /// way — the function being defined, while its clauses are confirmed).
    /// were compared at `ty` (`None`: they are types). What they are stuck on where they differ counts too ([`Self::assumed_where_they_differ`]): a side may reach such a
    /// what [`Elab::brought_here`] gave last, so that its words are gathered once
    /// What [`meta::MetaCxt::first_undetermined_in`] has found, as a datum of a message ([`meta::MetaCxt::undetermined_in`] has the same in words).
    /// what [`Self::asking_for_hovers`] has cost so far
    /// what [`Self::helpers_in_view`] has found out
    /// what [`Self::stuck_on`] forces. That counts steps: a few, where a search has been through `v`.
    /// What [`Self::writable_in`] gives at each of `levels` (`None` is a proof, which has no name). If the context notes names
    /// What `ask` gives, and what it has worked out of `written`, as for a goal with the environment `env`. `None` once the task's hovers have spent a sixteenth of the step limit on it.
    /// What `put` gives at this place, a term over `over` variables, with the constants of `unfold … in` as the text writes them.
    /// What `show` makes of the names of this context, to which the names that the last such print had are moved. What it changes is taken back.
    /// What `v` in `cx` is stuck on; for the constant of an `unfold … in`, which no line can name, the first definition that it waits for. No other definition is read.
    /// What a later task needs to show this context's goal `goal` (read back at this depth) in
    /// what can be shown unfolded.
    /// what costs steps to say beside a refusal is sought
    /// what each `let`'s definition has been read to ([`meta::Reading`]), for all the places of the declaration
    /// what each case of a call has noted of idle entries
    /// what is left of [`written_out::FOLDING_STEPS`]
    /// What is listed is worked out again by [`Cx::render`]'s rule over the terms that the record will show: a
    /// What is said of [`Self::a_form`]'s constant, which is shown by its name or by the `let` `by`.
    /// What is said of such an `abbrev`, `named`, which waits for `line`. Each definition is told by a whole path, since a shorter name may come by a `use` line that gives no right to unfold it.
    /// what is said of the first constant of an `unfold … in` that the printed terms show, by its name or by a `let` that holds it
    /// what is shown can be written here too.
    /// what is to be said of each term that waits for its type, or did: the session makes notes of those that the report shows
    /// What is told of the comparison at which a run stopped goes into `sink`, which outlives the task.
    /// what it opens, how many binders that stands beneath, and its type
    /// What of a goal's `record` is to be printed again. `goal` is the goal's type as it is to be shown, where that is not as recorded. Each
    /// What stands at the head of the type of this context's variable at `level`, as far as that is known by now
    /// What the `open` line of `o` opened, before its projections, as a term of this context, with its type.
    /// What the elaborator made the variable at `lvl` for, if no binder of the text stands for it.
    /// What the entry at `lvl` is defined as, if it is a definition.
    /// What the kernel says in `e` ([`Self::said_by_the_kernel`]), and the clause on what it shows: the variables that the text at `place` cannot write, then the
    /// What the level metavariable `p` stands for, as a message says it ("`?ℓ0` is the level
    /// What the reading of a hover's type with calls read through is granted, in steps ([`Self::read_back_for_a_hover`]): what a term in a message gets, whatever the hover's
    /// What the rule needs to know of the binder at `lvl` whose surface slot (if any) is
    /// what the rules around the term being elaborated have set for it
    /// What the terms that were shown have needed, for a later print of the same message.
    /// What the text at `cx` writes for what it cannot name, such as a recursive call for its hypothesis, as far as a print of `t` needs it. It may read values back, which counts steps.
    /// What the text here can write, to be asked about later.
    /// What the text writes for some values that stand here and that no text can write as they stand ([`WrittenAs`]; matches §20.7a): each value, with what is written for it. One list for all
    /// what this task keeps of its `unfold … in` forms; `None`: it was opened with no layer, and refuses the form
    /// What to do about a definition (`it`, or `them`) that does not unfold where this declaration needs it. What to write comes first and the
    /// What to do about a definition (`it`, or `them`) that this module may not unfold.
    /// When the declaration's elaboration is over: each hover type whose text showed a metavariable when it was
    /// Where a metavariable came from, as a datum of a message ([`meta::Origin::describe`] has the same in words).
    /// where a print with no cap of its own stops, while a [`Beginnings`] lives
    /// where a refusal at a resource limit reads what the task was deciding when it stopped
    /// where a refusal at a resource limit reads which of the mode switch's comparisons was being
    /// Where an omitted argument or field is written.
    /// where each replayed step sits in `applied`, by node address (`applied` holds the nodes,
    /// Where the metavariable `m` was introduced and what it stands for, as an error's place,
    /// Where the text binds the variable at `lvl` as `_`: the place of that `_`, if the variable's innermost binder in scope is one that is written so. None for a variable
    /// where to look for them when the declaration ends: [`unfold::HeldByLets::within`]'s place
    /// Whether `def` equals its body where `cx` stands. `sealed`: it is a sealed constant. An axiom has no body, and unfolds nowhere; every
    /// Whether `level` is one of the names, here or at one of the nearest [`MOST_LEAVES_ASKED`] leaves around. (It is asked for each line of a goal.)
    /// Whether `t`, a term of a goal's record, printed bare reads as the display would have shown it: it mentions none of the index unifier's toolkit ([`tidy`]).
    /// Whether a hover's type, which the rule prints as `text`, is read back. Where all of a file's types are recorded, only one that writes an argument in braces is, or in `⦃ ⦄` if a place is asked for.
    /// Whether a term that names the variables of the place at the levels `named` can hold a value for which the text writes something.
    /// Whether each name in `call` that a `let` or a match defines, where the call was noted, stands at the place with the value that it had. What was served for the call has read through such a
    /// Whether hover information is being recorded here: the session asked for it
    /// Whether something open stands in `t`. A solved metavariable is looked through, so `t` need not be zonked.
    /// Whether the group in hand is printed while its types are recorded. An editor shows a binder that
    /// Whether the pattern's variable `tok` may have been meant as a constructor of another spelling.
    /// Whether the terms `a` and `b` are calls of one definition, or one declared type at whatever arguments, or are both of one other kind of node.
    /// Whether the text of `t`, a type over this context, is whole in a goal's record. It is copied and laid out to see, under the record's cap, by names that are made for
    /// Whether the text projects from what it writes at `site`, `f.0`: what is added to that goes in brackets with it, `(f {A = T}).0`.
    /// whether the text showed a metavariable. (Types that are to be read back are kept without. In a build with debug assertions some types that showed none are
    /// Whether the variable at `level` is shown as a projection of a name, or by a name that is defined as it.
    /// whether the variable of `cx` at a level stands for a function that is being defined
    /// whether to record `info` at all (the editor wants it; `antt check` does not)
    /// whether to record where each projection `.f` and each label of a record term leads ([`Elab::note_projection`], [`Elab::note_label`]): set throughout an editor's analysis of a
    /// Whether what is made here leaves the entry at `level` behind ([`Display`]).
    /// Whether what is noted is a finished refusal, which keeps its place.
    /// which `tidy` computes away where that leaves a smaller term.
    /// which and why), since an admitted qualifying signature gets its entry at once
    /// which of [`Elab::info`], and its span
    /// which stands at that place.
    /// while the signature is read
    /// WHOLE context's assignment, [`LiveNames`]): the binders a goal would leave nameless —
    /// whose body's head is its own parameter (`Same A = A`) or a `let`; a sealed definition, also where an `unfolding` line unfolds it.
    /// Whose the unsolved metavariable `m` is, "the implicit argument {A} of `f`": a pruned, split
    /// whose type holds a metavariable.
    /// whose type still mentions an unsolved one or another hole — a fresh task knows nothing of
    /// Why sort `s` has no derived definition (§6.7), as a clause that
    /// why the patterns could not be written out
    /// with its last argument's own text, `f (g x`: the brackets that it leaves open are closed, if
    /// with no face put in
    /// with the printer and the copier to use them with ([`Pens`]).
    /// with what to do about it; if `omega_is_named`, not an operation that `omega` reads. Empty when there is none.
    /// without it, R1)
    /// worded ([`FailedTypes`], [`FailedFace`]) is given with its own kind at its own place, and one that was
    /// write; a generated one is shown by its hint, like a binder of a value read back.
    /// writes the binder by `name`, and only applied ([`crate::live_scope::LiveBinder::applied_only`]), and which arguments it writes in braces or leaves out: `skeleton` and `told` are
    /// writes. `writable`: of the place. `defined`: names to write for their values ([`Self::defined_at_a_blank`]). `None`: `t` stays as it is.
    /// written `surface`.
    /// written for its value, shown in goals as written rather than read back), by its binder's
    /// written placeholders (`_`) that a comparison solved and whose values are part of what is
    /// written there hides a way to write it, or that way's first segment, the next way counts too, as in a term that
    /// wrote back in a message; for another front end's text, the text itself on one line, its
    ahead_of_an_elim: Map<(usize, TmRef), Box<[Option<ImplicitBinder>]>>,
    antt_values::Cx,
    applied: Vec<(Rc<Lin>, Checkpoint)>,
    arguments_of_patterns: Vec<(BinderId, DefId, usize)>,
    as_built: Option<[TmId; 2]>,
    at: Map<*const Lin, usize>,
    at_sight: TypesAtSight,
    beginnings: Rc<std::cell::Cell<Option<usize>>>,
    block_in_hand: Option<(usize, crate::scope::ModuleId)>,
    bodies_read: BodiesRead,
    brought_last: std::cell::RefCell<Option<BroughtHere>>,
    built: std::cell::OnceCell<WrittenNow>,
    by_level(
    by_place: std::cell::OnceCell<Vec<(WrittenPair, Val)>>,
    Call(Val, Lvl),
    calls: Rc<std::cell::RefCell<Vec<WrittenFor>>>,
    checkpoints: usize,
    checkpoints: Vec<crate::live_scope::LiveMark>,
    clause: Span,
    comparing: Option<std::rc::Rc<ComparisonSink>>,
    const SOON: u64 = 1024;
    context: KCxt,
    cx: &'a KCxt,
    decided_as_told: Vec<(Span, antt_terms::syntax::MetaId)>,
    deciding: Option<QuestionSink>,
    deeper: (Vec<LevelKind>, unfold::HeldByLets),
    defined: std::cell::RefCell<(Option<Span>, Vec<(Lvl, [TmId; 2])>)>,
    depth: u32,
    display: Rc<Display>,
    el.metas.solved_so_far() as u64
    entries: Option<&[(u32, usize)]>,
    entries: Vec<(WrittenFor, u32)>,
    env: Option<Env>,
    env: Option<Env>,
    env: Option<Env>,
    Face(Option<Val>),
    filled: usize,
    fn a_capital_binds_at(&mut self, tok: TokIx, sort: SortRef) {
    fn a_form(&self, at: &Theory, d: DefId) -> Option<(String, Vec<String>)> {
    fn a_projection_follows(&self, site: Span) -> bool {
    fn all(self, at: &Asking<'_>, st: &mut Reader<'_, '_>) -> WrittenNow {
    fn and_not_in_scope(&mut self, more: &[NotInScope]) {
    fn apply(
    fn as_a_hover_writes(
    fn as_shown_in(&self, cx: &Cx, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    fn as_the_text_has_it(&self, node: (u32, crate::ast::TmRef)) -> Option<String> {
    fn as_the_text_writes(&self, el: &Elab<'_>, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    fn as_the_text_writes_at_the_end(
    fn asking<'f, R>(
    fn asking<R>(&self, el: &Elab<'_>, is_tidied: bool, ask: impl FnOnce(&Asking<'_>) -> R) -> R {
    fn asking_for_hovers<R>(
    fn assign(&mut self, lvl: usize, b: crate::live_scope::LiveBinder) {
    fn block_as_data(&self, c: DefId) -> Vec<crate::matter::NamedItem> {
    fn bound_once(
    fn built(&self, at: &Asking<'_>, st: &Reader<'_, '_>) -> &WrittenNow {
    fn by_live_names<'a, R>(
    fn by_place(
    fn by_the_lets_at_a_blank(
    fn by_their_places(
    fn checkpoint(&mut self) -> Checkpoint {
    fn compute_long_terms_later(
    fn compute_parts_later(
    fn compute_sides_later_over<const N: usize>(
    fn constructor_of_the_sort_like(
    fn data_type_seen(&self, st: &Reader<'_, '_>, ty: Val) -> Option<SortRef> {
    fn decided_by(
    fn define_as(
    fn defined_at_a_blank(
    fn deref(&self) -> &AmbientShared {
    fn deref_mut(&mut self) -> &mut AmbientShared {
    fn described_as_data(&self, m: antt_terms::syntax::MetaId) -> crate::matter::reason::StandsFor {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn facts(
    fn fields_of(
    fn fill_in_hover_types(&mut self, root: &Cx, st: &mut Reader<'_, '_>) {
    fn fill_in_the_jobs(&mut self, root: &Cx, st: &mut Reader<'_, '_>, jobs: &mut [NfJob]) {
    fn fill_to(&mut self, cx: &Cx, st: &Reader<'_, '_>, el: &Elab<'g>, depth: usize, scan: bool) {
    fn filled_in(
    fn finish_goal_records(&mut self, st: &mut Reader<'_, '_>) {
    fn finish_nf_jobs(&mut self, root: &Cx, st: &mut Reader<'_, '_>, refusal: Option<&ElabError>) {
    fn form_shown(
    fn forms_at_the_end(&self, el: &Elab<'_>) -> Option<&unfold::HeldByLets> {
    fn free_way<'n>(&self, cx: Option<&Cx>, name: &'n str) -> Option<&'n str>
    fn functions_in_hand(&self) -> Vec<FunctionInHand> {
    fn functions_in_hand_now_or_before(&self) -> Vec<FunctionInHand> {
    fn functions_placed(&self) -> Vec<(Lvl, Name, Telescope)> {
    fn has_a_sections_place(&self, lvl: Lvl) -> Cx {
    fn head(&self, ts: &Terms, st: &Reader<'_, '_>) -> Option<u32> {
    fn head_behind(&self, mut d: antt_terms::syntax::DefId) -> Option<TmId> {
    fn head_in_the_text(&self, origin: &meta::Origin) -> Option<String> {
    fn head_named_at(&self, ast: &Ast, node: crate::ast::TmRef) -> Option<super::NamedHead> {
    fn hold(&mut self, cx: &Cx, el: &Elab<'g>) {
    fn holed_among_these(&self, cx: Option<&Cx>, terms: &[TmId], also: &[DefId]) -> error::Legend {
    fn hover_cap(&self) -> (usize, crate::report::CutBy) {
    fn hover_dropped(&self, bytes: usize) {
    fn hover_pens(&self, cap: usize, shared: bool) -> Pens<'a> {
    fn hover_place(&self) -> Place {
    fn hover_printed(&self, bytes: usize) {
    fn hover_steps(&self) -> u64 {
    fn hover_text(
    fn in_brackets_if_projected(&self, site: Span) -> &'static str {
    fn in_operator_form(&self, head: &str, site: Span) -> bool {
    fn in_the_guest(&self, terms: &Terms, tree: u32, guest: &crate::ast::Guest) -> Cx {
    fn is_definition(&self, st: &Reader<'_, '_>, lvl: u32) -> bool {
    fn is_empty(&self) -> bool {
    fn is_read_back(&self, text: &str) -> bool {
    fn is_written_whole(&self, st: &mut Reader<'_, '_>, el: &Elab<'_>, t: TmId) -> bool {
    fn item_spelled(
    fn its_defined_names_stand(
    fn job_for_a_part(
    fn job_over(
    fn job_to_show_computed(
    fn job_with_no_types(
    fn jobs_for_the_goal_around(
    fn jobs_for_the_words_of(&mut self, refusal: &ElabError) -> Vec<NfJob> {
    fn keep_for_its_head(
    fn kernel_error_by(
    fn leave_as_quoted(&mut self, as_quoted: [bool; 2]) {
    fn lent_behind<'s>(&'s self, name: &'s str) -> impl Iterator<Item = &'s str> {
    fn lets_among_the_opened(&self, spec: &NfSpec) -> Vec<u32> {
    fn lets_to_show(
    fn level_decided_by(&self, p: antt_terms::level::LevelParam) -> crate::message::Parts {
    fn level_place(
    fn level_shown(
    fn list_as_unreachable(&mut self, holes: Vec<(Span, Option<String>)>, shown: &str) {
    fn matched_levels(&self) -> Vec<u32> {
    fn may_be_a_misspelling(&self, tok: TokIx) -> bool {
    fn may_stand_in(&self, at: &Asking<'_>, st: &Reader<'_, '_>, named: &[u32]) -> bool {
    fn module_said(&self, module: &str) -> String {
    fn name_in_the_text(&self, (tree, node): (u32, crate::ast::TmRef)) -> Option<String> {
    fn named_as_stated(&self, cx: Option<&Cx>, whole: &str) -> crate::matter::NamedItem {
    fn named_for(&self, symbols: impl Iterator<Item = DefId>) -> Vec<String> {
    fn names(&self, level: Lvl) -> bool {
    fn names_a_record(&self, st: &mut Reader<'_, '_>, el: &Elab<'_>, ty: Val) -> Option<DefId> {
    fn names_end_at(self, at: &Asking<'_>) -> Option<u32> {
    fn names_that_are_arguments(&self) -> crate::hash::Set<Span> {
    fn naming_a_member(
    fn nearest(&self, most: usize) -> impl Iterator<Item = &Self> {
    fn new(
    fn not_fit_for_the_kernel(
    fn not_in_scope(&self, shown: &ShownMetas) -> error::Legend {
    fn not_named(&self, named: &[&str], metas: &ShownMetas) -> ShownMetas {
    fn note_a_type_not_shown(&mut self, at: At, kind: InfoKind, run: Run) {
    fn note_field(
    fn note_node_at(
    fn note_node_below(
    fn note_the_terms_that_wait(&mut self, refused_at: Option<Span>) {
    fn noted(&self, at: &Asking<'_>, st: &Reader<'_, '_>) -> &NotedHere {
    fn of_a_form(
    fn of_an_abbreviation(
    fn of_one_head(&self, a: TmId, b: TmId) -> bool {
    fn of_values(env: Env) -> WrittenHere {
    fn open_as(
    fn open_levels_in(&self, e: &Denied, said: &crate::message::Parts) -> error::Legend {
    fn opened_head(
    fn opened_in(
    fn opens_with_its_line(&self, cx: &Cx, c: DefId) -> Option<Vec<(DefId, String)>> {
    fn origin_as_data(&self, o: &meta::Origin) -> crate::matter::reason::Origin {
    fn part(&self, level: Lvl) -> Option<TermFor> {
    fn parts_wanted(&self, st: &Reader<'_, '_>, ty: Val) -> Option<PartsWanted> {
    fn past_the_numbered(
    fn pens_for<'e, 'a>(
    fn place(&self, el: &Elab<'_>) -> Place {
    fn place_of(&self, m: antt_terms::syntax::MetaId) -> error::Related {
    fn place_of_the_token(&self, at: Span) -> Option<crate::message::Place> {
    fn printed(&mut self, n: usize) {
    fn private_part(&self, level: Lvl) -> Option<TermFor> {
    fn push(&mut self, b: crate::live_scope::LiveBinder) {
    fn put(
    fn put(&self, at: &Asking<'_>, st: &mut Reader<'_, '_>, over: u32, t: TmId) -> TmId {
    fn put_as_built(
    fn put_as_far_as_read(
    fn put_in_a_record(
    fn put_in_a_record(
    fn putting(
    fn read(&self, at: &Asking<'_>, st: &mut Reader<'_, '_>) -> &WrittenNow {
    fn read_back_for_a_hover(
    fn read_back_the_arrows(
    fn reads_bare(&self, t: TmId) -> bool {
    fn ready_to_show(
    fn record_anew(
    fn record_of_the_variable(
    fn reference(st: &Reader<'_, '_>, node: Node<'_>) -> Option<Tm> {
    fn refused_by_the_fields_of<F: Into<crate::matter::Matter>>(
    fn render(
    fn restore(&mut self, (mark, n): Checkpoint) {
    fn run_in(&self, cx: &Cx, st: &Reader<'_, '_>) -> Run {
    fn said_and_whose(
    fn said_by_the_kernel(
    fn said_by_the_ways_to(&self, item: antt_text::copy::Referent, name: &str) -> Said {
    fn say_so_by(&self, lets: &unfold::HeldByLets, cx: Option<&Cx>, refusal: &mut ElabError) {
    fn say_what_the_call_could_not_compute(
    fn scope(&mut self) -> &mut crate::live_scope::LiveScope<'g> {
    fn scope_under(
    fn sealed_as(&self, d: DefId) -> Option<(std::sync::Arc<str>, bool)> {
    fn settle<'e, 'a>(
    fn settle_at<'e, 'a>(
    fn settle_for<'e, 'a>(
    fn shares(&self, st: &Reader<'_, '_>, cx: &KCxt) -> Option<u32> {
    fn show_term_as_a_hover(
    fn show_term_at(&self, st: &mut Reader<'_, '_>, el: &Elab<'_>, t: TmId, depth: u32) -> Part {
    fn show_term_placed(
    fn show_term_with_texts(
    fn show_term_within(
    fn show_terms_naming_as_far_as(
    fn shown_there(
    fn shown_tm(
    fn shown_together_naming(
    fn shown_with_its_term(
    fn shut_among(&self, cx: &Cx, met: &[DefId]) -> (error::Legend, Vec<DefId>) {
    fn shut_here(
    fn shut_in(&self, c: DefId, declared_as: &str, unfoldable: bool) -> Option<String> {
    fn slot(&self, id: BinderId) -> Option<Option<(Lvl, Name, Option<TmId>)>> {
    fn so_far(self) -> WrittenNow {
    fn stated(&self, cx: Option<&Cx>, name: &str) -> Said {
    fn step(&mut self, step: impl FnOnce() -> LiveStep) {
    fn step(&self, ev: LinEv) -> Option<Rc<Lin>> {
    fn step_defining(&self, ev: LinEv, elaborated: AsElaborated) -> Option<Rc<Lin>> {
    fn stretch_of_text(
    fn stuck_at(&self, at: &Theory, st: &mut Reader<'_, '_>, v: Val) -> Option<DefId> {
    fn stuck_on(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: Val) -> Option<DefId> {
    fn surface_name_of(
    fn take(&mut self, step: LiveStep, seen: seen::Seen<'g>, here: &BroughtHere) -> Option<usize> {
    fn tell_at_the_horizon(
    fn tell_the_sides_their_variables(&mut self, cx: &Cx) {
    fn tells_nothing(&self) -> bool {
    fn text(st: &Reader<'_, '_>, (t, bound): (Text, u32), of: Val, room: &Cell<u32>) -> TmId {
    fn text_key(&self, written: Written<'_>) -> Option<TextKey> {
    fn the_newest(
    fn the_solvers_reason(&self, e: &unify::UnifyError) -> error::Legend {
    fn the_solvers_reason_as_data(
    fn those_that_stand_in(
    fn through_grant(&self) -> Option<u64> {
    fn to_read(
    fn to_show_computed(
    fn to_unfold(&self, it: &str) -> String {
    fn value(st: &Reader<'_, '_>, ty: Val, room: &Cell<u32>) -> Option<TmId> {
    fn waits_on_in_words(
    fn warns_at_a_data_type(&mut self, tok: TokIx, sort: SortRef, bound_in: BoundIn) {
    fn warns_of_a_variable(
    fn whose_blanks(&self, shown: &ShownMetas) -> error::Legend {
    fn without_unfolding(it: &str) -> String {
    fn writes_the_projection(&self, head: &str, site: Span) -> bool {
    fn written_at(&self, site: Span) -> &str {
    fn written_lets_named_by(
    fn written_out_if_small(&self, t: TmId) -> TmId {
    fn written_out_or_naming_lets(
    fn zonk_at_the_end(
    folding_left: std::cell::Cell<u64>,
    for _ in 0..8 {
    for t in terms.iter().filter(|_| fields) {
    forms: std::cell::OnceCell<Box<unfold::HeldByLets>>,
    found.into_iter().map(|(l, ty)| (ty, l)).collect()
    from: Vec<Val>,
    functions.iter().filter_map(one).collect()
    functions: &[FunctionInHand],
    gathers: Gather,
    goals_kept: Option<GoalSink>,
    guest: Option<(u32, u32)>,
    heads: Option<Set<u32>>,
    held: Vec<(BinderId, usize, Checkpoint)>,
    helpers_bodies: std::cell::RefCell<Map<antt_terms::syntax::MetaId, Option<(u32, TmId)>>>,
    hovers_asked_for: std::cell::Cell<u64>,
    hypotheses: std::cell::RefCell<Option<Rc<HypothesesAbove>>>,
    hypotheses: Vec<Rc<HypothesesAbove>>,
    idle: call_words::Idle,
    if let Form::Data(d, sort, ..) = st.m.view(v) {
    if soon.is_ok() || steps <= SOON {
    if st.steps() <= until { Ok(t) } else { Err(t) }
    in_private: std::cell::RefCell<Vec<TermFor>>,
    InAMark(TmId, Lvl),
    info: usize,
    is_a_function: &'a dyn Fn(Lvl) -> bool,
    is_a_leafs: bool,
    Itself,
    k: &KCxt,
    k: &KCxt,
    k: &KCxt,
    k: &KCxt,
    k: &KCxt,
    k: &KCxt,
    k: &KCxt,
    k: &KCxt,
    kept: &[antt_terms::syntax::MetaId],
    kept: &[antt_terms::syntax::MetaId],
    kept: &[antt_terms::syntax::MetaId],
    kept: &[antt_terms::syntax::MetaId],
    kept: &[antt_terms::syntax::MetaId],
    kept: &[antt_terms::syntax::MetaId],
    kept: Option<Box<(Reach, u32, Theory)>>,
    last_prints: std::cell::RefCell<Vec<(std::sync::Arc<antt_text::show::Term>, NfJob)>>,
    let (graph, mut sizes) = (
    let (mut head, mut given) = (st.peek(ty), 0);
    let (ts, depth) = (st.ts, k.lvl().0);
    let (ts, mut fields, mut named) = (st.ts, false, Set::<u32>::default());
    let (ty, v) = (ty.map(|ty| k.here(st, ty)), k.here(st, v));
    let (until, here) = (st.steps() + steps / 4, k.here(st, v));
    let (until, v) = (st.steps().saturating_add(steps), k.here(st, v));
    let before = std::mem::replace(&mut st.has_a_share, true);
    let e = (lvl < depth).then(|| st.m.at_level(env, lvl))?;
    let fit = |level| level < below;
    let how = How {
    let left_out = ts.add(Tm::Meta(antt_terms::quote::LEFT_OUT));
    let lets = (lets, k.lvl().0);
    let lets = lets.map(|it| {
    let mut found = std::collections::BTreeMap::new();
    let mut met = 0;
    let mut todo = vec![(spec.goal, spec.depth)];
    let mut todo = vec![graph];
    let mut v = st.peek(v);
    let n = k.lvl().0;
    let one = |(lvl, name, _, telescope): &FunctionInHand| {
    let over = antt_text::copy::NOTHING_KNOWN;
    let shown = type_at_sight(st, ty)?;
    let Some((mut m, mut given)) = the_metavariable_that_is_a_type(st, ty) else {
    let soon = read_back_as_far_as_it_goes(k, st, ty, v, kept, steps.min(SOON));
    let t = st.quote_folded(k.q().until(until), (ty, v), Some(kept), lets);
    let t = st.quote_to_the_letter(k.q().until(until), v, kept, (names_through, lets));
    let told = |l| Some((l as usize, Some(type_at_sight_of(k, st, l)?)));
    let ts = el.terms();
    let ty = (k.lookup(st, k.lvl().0.checked_sub(1 + level)?))?.ty;
    let uncounted = &mut termmap::Uncounted::in_a_task(el.seen.stack());
    let until = st.steps().saturating_add(steps * 3 / 7);
    let v = k.here(st, v);
    lets: (u32, usize),
    lets: Option<&meta::NamedLets>,
    lets: Vec<(u32, TmId)>,
    level: u32,
    level_names: Vec<std::sync::Arc<str>>,
    lin: Option<Rc<Lin>>,
    lines_too_large: std::cell::Cell<u32>,
    live_names: Option<(LiveNames<'a>, meta::LiveLets)>,
    look_ups: lookup::Kept<'a>,
    Lvl,
    match st.m.view(head) {
    match st.m.view(st.peek(ty)) {
    metas: &'a meta::MetaCxt,
    metas: &meta::MetaCxt,
    Name(Lvl),
    named.into_sorted().filter_map(told).collect()
    named_to_unfold: Vec<(DefId, DefId, Span)>,
    names: std::cell::RefCell<Vec<Lvl>>,
    names: Vec<(TokIx, Vec<String>)>,
    names_of_prints: std::cell::Cell<Option<(seen::Seen<'a>, BroughtHere, LiveNames<'a>)>>,
    narrowed_as_told: Vec<(
    None
    not_admitted: NotAdmittedSink,
    noted: std::cell::OnceCell<NotedHere>,
    noted: std::cell::RefCell<Vec<WrittenFor>>,
    noted_in: KCxt,
    noted_in: KCxt,
    of_a_goal: bool,
    of_holes_as_told: meta::OfHoles,
    OfASubtype,
    open: bool,
    opened: Option<std::sync::Arc<[crate::scope::OpenedHere]>>,
    opened: std::cell::RefCell<Vec<TermFor>>,
    opened_in_clauses: Vec<OpenedInAClause>,
    origin: Checkpoint,
    outer: Option<Rc<HypothesesAbove>>,
    outer: Option<WrittenList>,
    Partial,
    parts: std::cell::RefCell<Vec<TermFor>>,
    place: Option<WrittenAt>,
    printed: Few<(TmId, ContextNames)>,
    printed_early: Vec<PrintedEarly<'a>>,
    prints_for_a_host: std::cell::RefCell<Vec<(std::sync::Weak<antt_text::show::Term>, NfJob)>>,
    pub a_hole_in_the_group: bool,
    pub amb: Ambient,
    pub assumed: Vec<(TmId, u32)>,
    pub ast: &'a Ast,
    pub call: Option<Val>,
    pub cof: Val,
    pub decided: Vec<antt_terms::syntax::MetaId>,
    pub declared: std::sync::Arc<[std::sync::Arc<str>]>,
    pub fn alias(&self, lvl: Lvl, name: Name, id: BinderId) -> Cx {
    pub fn and_whose(&self, why: error::Why, metas: &ShownMetas) -> error::Why {
    pub fn anon(&self) -> Name {
    pub fn assuming(&self, k: KCxt, clause: TmId) -> Cx {
    pub fn because(&self, e: &unify::UnifyError) -> error::Why {
    pub fn because_and_whose(&self, e: &unify::UnifyError, metas: &ShownMetas) -> error::Why {
    pub fn bind_function(
    pub fn bind_hidden(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val) -> Cx {
    pub fn bind_id(&self, st: &mut Reader<'_, '_>, name: Name, id: BinderId, ty: Val) -> Cx {
    pub fn bind_phantom(&self, id: BinderId, name: Option<Name>) -> Cx {
    pub fn bind_unwritten(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val) -> Cx {
    pub fn bind_written(
    pub fn data_read(&self, id: DataId) -> Option<&'a antt_terms::data::DataDecl> {
    pub fn def_body_read(&self, id: DefId) -> Option<&'a antt_terms::globals::DefBody> {
    pub fn def_read(&self, id: DefId) -> Option<seen::DefIface<'a>> {
    pub fn define(&self, st: &mut Reader<'_, '_>, name: Name, id: BinderId, ty: Val, v: Val) -> Cx {
    pub fn define_hidden(&self, st: &mut Reader<'_, '_>, name: Name, ty: Val, v: Val) -> Cx {
    pub fn define_shown(
    pub fn definition_at(&self, st: &Reader<'_, '_>, lvl: u32) -> Option<Val> {
    pub fn described(&self, m: antt_terms::syntax::MetaId) -> String {
    pub fn displaying(
    pub fn extend(&mut self, more: ShownMetas) {
    pub fn is_empty(&self) -> bool {
    pub fn keep_comparison_in(&mut self, sink: std::rc::Rc<ComparisonSink>) {
    pub fn keep_goals_in(&mut self, sink: GoalSink) {
    pub fn keep_printed(
    pub fn keep_question_in(&mut self, sink: QuestionSink) {
    pub fn keep_what_was_not_admitted_in(&mut self, sink: NotAdmittedSink) {
    pub fn kernel_error_in(
    pub fn kernel_ix(&self, ix: BinderId) -> Option<antt_terms::syntax::Ix> {
    pub fn local(
    pub fn lvl(&self) -> Lvl {
    pub fn mk(&mut self, span: Span, tm: antt_terms::syntax::Tm) -> TmId {
    pub fn module_prefix_of(&self, gl: &seen::Row<'_>) -> Option<(u32, u32)> {
    pub fn name(&self, t: TokIx) -> Name {
    pub fn name_of(
    pub fn new(
    pub fn new(k: KCxt) -> Cx {
    pub fn normal_form_job(
    pub fn note(&mut self, metas: &meta::MetaCxt, ts: &Terms, t: TmId) {
    pub fn note_as_recorded(&mut self, metas: &meta::MetaCxt, ts: &Terms, t: TmId) {
    pub fn note_level(&mut self, metas: &meta::MetaCxt, l: &antt_terms::level::Level) {
    pub fn note_solutions(&mut self, metas: &meta::MetaCxt) {
    pub fn read_where_names(
    pub fn record_read(
    pub fn said(&self, name: &str) -> Said {
    pub fn said_in(&self, cx: &Cx, name: &str) -> Said {
    pub fn show_goal(
    pub fn show_term(&self, st: &mut Reader<'_, '_>, el: &Elab<'_>, t: TmId) -> Part {
    pub fn show_tm(&self, cx: &Cx, st: &mut Reader<'_, '_>, t: TmId) -> Part {
    pub fn show_tm_metas(&self, cx: &Cx, st: &mut Reader<'_, '_>, t: TmId) -> (Part, ShownMetas) {
    pub fn show_tm_with_texts(
    pub fn show_two_vals_metas(
    pub fn show_two_vals_metas_capped(
    pub fn show_val(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: &Val) -> Part {
    pub fn show_val_metas(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: &Val) -> (Part, ShownMetas) {
    pub fn source_of(&self, t: TmRef) -> String {
    pub fn span(&self, t: TmRef) -> Span {
    pub fn terms(&self) -> &'a Terms {
    pub fn text(&self, t: TokIx) -> &'a str {
    pub fn then_whose(&self, why: error::Legend, metas: &ShownMetas) -> error::Legend {
    pub fn underived(&self, s: SortRef) -> (UnderivedWhy, String) {
    pub fn what_the_text_writes(&self, cx: &Cx, st: &mut Reader<'_, '_>, t: TmId) -> WrittenHere {
    pub fn whose(&self, shown: &ShownMetas) -> error::Legend {
    pub fn with_kernel(&self, k: KCxt) -> Cx {
    pub form: Option<Box<crate::matter::reason::Clause>>,
    pub goals: Vec<Goal>,
    pub info: Vec<Info>,
    pub is: FaceIs,
    pub k: KCxt,
    pub level_bounds: antt_text::copy::LevelBounds,
    pub level_names: Vec<String>,
    pub levels: Vec<LevelParam>,
    pub metas: meta::MetaCxt,
    pub modules: ModulePrefix,
    pub names: Option<Rc<ContextNames>>,
    pub nf_jobs: Vec<NfJob>,
    pub not_in_scope: Few<NotInScope>,
    pub notes: Vec<Note>,
    pub of_an_abbrev: bool,
    pub opaque_fns: Vec<OpaqueFn>,
    pub opened: std::sync::Arc<[crate::scope::OpenedHere]>,
    pub printed: Few<(TmId, ContextNames)>,
    pub record_info: bool,
    pub record_projections: bool,
    pub seen: seen::Seen<'a>,
    pub shown_as: Few<(antt_terms::syntax::MetaId, std::rc::Rc<str>)>,
    pub signature_state: Option<crate::report::Signature>,
    pub solved_late: Vec<(String, Span, u64)>,
    pub spans: Spans,
    pub src: &'a str,
    pub terms: Vec<antt_terms::syntax::MetaId>,
    pub toks: &'a Tokens,
    pub unnamed_hyps: FewNames,
    pub val: Val,
    pub waiting: Vec<crate::report::Waits>,
    pub where_fns: lift::WhereFns,
    pub where_names: std::sync::Arc<[std::sync::Arc<str>]>,
    pub whole_types: Option<HoverRoom>,
    pub woken_failures: Vec<(meta::ConstraintId, unify::UnifyError)>,
    pub worked_for: Vec<Option<crate::report::Origin>>,
    pub(crate) arenas: Vec<&'a Ast>,
    pub(crate) binders_at_holes: Vec<(Span, Reach)>,
    pub(crate) body_symbols: std::cell::RefCell<LineSymbols>,
    pub(crate) dead: Vec<DeadText>,
    pub(crate) filled: Vec<Filled>,
    pub(crate) fn a_refusal_is_noted(&self) -> bool {
    pub(crate) fn after_what_no_text_names(&mut self, first: Few<NotInScope>) {
    pub(crate) fn as_a_call_writes(&self, cx: &Cx, t: TmRef) -> String {
    pub(crate) fn as_elaborated(&self) -> Vec<AsElaborated> {
    pub(crate) fn as_shown(&self, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    pub(crate) fn as_written(&self, t: TmRef) -> String {
    pub(crate) fn asking_to_unfold(
    pub(crate) fn asks_first_for(
    pub(crate) fn at_a_leaf(&self) -> Cx {
    pub(crate) fn before_a_match(&self, names: impl Iterator<Item = Name>) -> Cx {
    pub(crate) fn before_the_argument(&self, name: Name) -> Cx {
    pub(crate) fn binder_steps(&self) -> Option<Vec<&Lin>> {
    pub(crate) fn blank_that_binds(&self, terms: &Terms, lvl: Lvl) -> Option<Span> {
    pub(crate) fn bound_as_blanks(&self, terms: &Terms, few: usize) -> Vec<(Lvl, Span)> {
    pub(crate) fn brought_here(&self) -> BroughtHere {
    pub(crate) fn but_left_behind(&self) -> Option<Vec<bool>> {
    pub(crate) fn but_unnamed_hypotheses(&self) -> Vec<bool> {
    pub(crate) fn can_write<'n>(&self, cx: &Cx, name: &'n str) -> Option<&'n str>
    pub(crate) fn claiming(&self, names: impl IntoIterator<Item = Name>, is: Option<Lvl>) -> Cx {
    pub(crate) fn compute_sides_later(
    pub(crate) fn computes_under_a_line(&self, cx: &Cx, def: DefId) -> Option<bool> {
    pub(crate) fn constructor_named(
    pub(crate) fn constructor_spelled_like(
    pub(crate) fn copier(&self) -> antt_text::copy::Copier<'a> {
    pub(crate) fn deciding<Q: Into<Deciding>>(
    pub(crate) fn deciding_from_here_on<Q: Into<Deciding>>(&self, what: impl FnOnce() -> Q) {
    pub(crate) fn declared_type(&self, kernel: KernelRef) -> Option<TmId> {
    pub(crate) fn define_hidden_as(
    pub(crate) fn defines(&self, ts: &Terms, level: Lvl, definition: TmId) {
    pub(crate) fn describes(&self, origin: &meta::Origin) -> String {
    pub(crate) fn determined_below(&self) -> Lvl {
    pub(crate) fn displaying_a_clause(
    pub(crate) fn fields_that_can_be_named(&self, ty: TmId) -> Option<Vec<Option<TmId>>> {
    pub(crate) fn finds_undetermined<F: Into<crate::matter::Matter>>(
    pub(crate) fn finish(
    pub(crate) fn first_open_as_data(
    pub(crate) fn fits(&self, label: ArgLabel, binder: &ImplicitBinder) -> bool {
    pub(crate) fn fits_in_other_brackets<'b>(
    pub(crate) fn for_a_print(&self) -> bool {
    pub(crate) fn forms(&self, cx: &Cx, el: &Elab<'_>) -> &unfold::HeldByLets {
    pub(crate) fn gather(&mut self, what: Gather) {
    pub(crate) fn goals_changed_from(&self, from: usize) {
    pub(crate) fn guard_of(&self, c: DefId) -> Vec<DefId> {
    pub(crate) fn has_the_hypotheses(
    pub(crate) fn head_of(&self, e: TmRef, span: Span) -> At {
    pub(crate) fn head_to_write(&self, origin: &meta::Origin) -> Option<String> {
    pub(crate) fn holds_in_private(
    pub(crate) fn holds_something_open(&self, t: TmId) -> bool {
    pub(crate) fn how_to_give(&self, left_out: &meta::Origin) -> String {
    pub(crate) fn identity(&self) -> (usize, Held) {
    pub(crate) fn in_other_brackets<'b>(
    pub(crate) fn is_shown_as_a_part(&self, level: Lvl) -> bool {
    pub(crate) fn is_written_as_a_part(&self, (level, value): (Lvl, Val), written: TmId) {
    pub(crate) fn is_written_by_the_name(&self, ts: &Terms, (level, value): (Lvl, Val), name: Lvl) {
    pub(crate) fn is_written_for_its_value(
    pub(crate) fn item_to_write(&self, head: meta::HeadItem) -> Option<String> {
    pub(crate) fn job_of_a_goal(
    pub(crate) fn keep_the_place(&mut self, cx: &Cx) {
    pub(crate) fn label_named(&self, label: &str) -> crate::matter::NamedItem {
    pub(crate) fn leaves_behind(&self, level: Lvl) -> bool {
    pub(crate) fn leaving_behind(&self, own: impl IntoIterator<Item = Lvl>) -> Cx {
    pub(crate) fn legible_at_a_face(
    pub(crate) fn look_later_for_what_it_is_stuck_on(
    pub(crate) fn looked_at_quietly<R>(&self, look: impl FnOnce(&meta::MetaCxt, &Terms) -> R) -> R {
    pub(crate) fn made_for(&self, el: &Elab<'_>, lvl: Lvl) -> Option<MadeFor> {
    pub(crate) fn met_sealed(&mut self, c: DefId) {
    pub(crate) fn name_at(&self, tok: TokIx) -> At {
    pub(crate) fn name_in_hand(&self, tok: TokIx) -> Name {
    pub(crate) fn named_as_said(&self, whole: &str) -> crate::matter::NamedItem {
    pub(crate) fn named_as_shown(&self, shown: &str) -> crate::matter::NamedItem {
    pub(crate) fn named_as_written(
    pub(crate) fn named_at(&self, tok: TokIx) -> crate::matter::NamedItem {
    pub(crate) fn named_bare(&self, bare: &str, whole: Option<&str>) -> crate::matter::NamedItem {
    pub(crate) fn named_bare_of(&self, whole: &std::sync::Arc<str>) -> crate::matter::NamedItem {
    pub(crate) fn named_extension(&self, name: &str) -> crate::matter::NamedItem {
    pub(crate) fn named_implicit(&self, binder: &ImplicitBinder) -> crate::matter::NamedItem {
    pub(crate) fn named_in(&self, cx: &Cx, whole: &str) -> crate::matter::NamedItem {
    pub(crate) fn named_label(&self, label: ArgLabel) -> crate::matter::NamedItem {
    pub(crate) fn named_so(&self, written: &str, whole: Option<&str>) -> crate::matter::NamedItem {
    pub(crate) fn names_by_level(&self) -> Vec<(u32, BinderId)> {
    pub(crate) fn nested_action_at(&self, el: &Elab<'_>, lvl: Lvl) -> Option<String> {
    pub(crate) fn nested_actions(&self, el: &Elab<'_>) -> Vec<(Lvl, String)> {
    pub(crate) fn note_binder(&mut self, cx: &Cx, st: &mut Reader<'_, '_>, tok: TokIx) {
    pub(crate) fn note_label(
    pub(crate) fn note_once(&mut self, note: Note) {
    pub(crate) fn note_projection(
    pub(crate) fn note_reads(&self, st: &mut Reader<'_, '_>) {
    pub(crate) fn note_that_nothing_is_open(&self) {
    pub(crate) fn note_the_arrows(
    pub(crate) fn note_words(&mut self, at: At, words: &str, run: Option<Run>) {
    pub(crate) fn noting_what_has_holes(
    pub(crate) fn of(cx: &Cx, st: &mut Reader<'_, '_>, el: &Elab<'g>) -> LiveNames<'g> {
    pub(crate) fn of_a_goal(env: Env) -> WrittenHere {
    pub(crate) fn opaque_fn(&self, tok: TokIx) -> Option<&OpaqueFn> {
    pub(crate) fn open(&self, m: antt_terms::syntax::MetaId) -> crate::matter::clauses::Open {
    pub(crate) fn open_by_its_own_origin(
    pub(crate) fn opened_here(&self) -> &std::sync::Arc<[crate::scope::OpenedHere]> {
    pub(crate) fn parameters_passed(&self, gl: &seen::Row<'_>, passes: &ast::Passes) -> u32 {
    pub(crate) fn passed_over(
    pub(crate) fn passing_over(&self, blanks: impl Iterator<Item = (Lvl, Span)>) -> Cx {
    pub(crate) fn place(&self) -> Place {
    pub(crate) fn place_in_a_leaf(&self) -> Option<WrittenAt> {
    pub(crate) fn place_of_text(
    pub(crate) fn printing_beginnings(&self, bytes: usize) -> Beginnings {
    pub(crate) fn quoted(&self, t: TmRef) -> crate::matter::Quoted {
    pub(crate) fn quoted_as_kept(&self, text: &str) -> crate::matter::Quoted {
    pub(crate) fn quoted_at(&self, at: Span) -> &'a str {
    pub(crate) fn quoted_span(&self, at: Span) -> crate::matter::Quoted {
    pub(crate) fn reach(&self) -> Reach {
    pub(crate) fn read_back_a_formula(
    pub(crate) fn read_by(self, lvl: Lvl, skeleton: &[Option<ImplicitBinder>]) -> Cx {
    pub(crate) fn recording(&self) -> bool {
    pub(crate) fn rests_on(
    pub(crate) fn root(&self) -> Cx {
    pub(crate) fn said_by_the_kernel_in(
    pub(crate) fn said_of(&self, item: KernelRef, name: &str) -> Said {
    pub(crate) fn say_what_a_form_waits_for(&self, cx: &Cx, refusal: &mut ElabError) {
    pub(crate) fn say_what_the_text_cannot_name(
    pub(crate) fn scope(&mut self) -> &mut crate::live_scope::LiveScope<'g> {
    pub(crate) fn seal(&self, c: DefId) -> (TmId, TmId, TmId) {
    pub(crate) fn show_beneath(
    pub(crate) fn show_formula_read_back(
    pub(crate) fn show_terms_naming(
    pub(crate) fn shown(
    pub(crate) fn shown_together(
    pub(crate) fn shown_together_with(
    pub(crate) fn shown_val(
    pub(crate) fn shut_among_all_mentioned(&self, cx: &Cx) -> error::Legend {
    pub(crate) fn sync(&mut self, cx: &Cx, st: &mut Reader<'_, '_>, el: &Elab<'g>) {
    pub(crate) fn tells_of_its_hypotheses_apart(&mut self) {
    pub(crate) fn the_match_defines(
    pub(crate) fn the_sides_are(
    pub(crate) fn the_sides_were_not_found_to_differ(&mut self) {
    pub(crate) fn the_text_writes(
    pub(crate) fn two_types(
    pub(crate) fn two_types_further_on(
    pub(crate) fn undetermined_as_data(
    pub(crate) fn undetermined_level_as_data(
    pub(crate) fn unfolds_here(&self, cx: &Cx, def: DefId, sealed: bool) -> bool {
    pub(crate) fn unnamed_hyp_levels(&self) -> Vec<Lvl> {
    pub(crate) fn waits_on(&self, cx: &Cx, st: &mut Reader<'_, '_>, ty: Val) -> error::Legend {
    pub(crate) fn waits_on_as(
    pub(crate) fn what_decides(&self, open: meta::Undetermined) -> crate::matter::NotYet {
    pub(crate) fn whole(&self, e: TmRef) -> At {
    pub(crate) fn whole_name_at(&self, t: TokIx) -> String {
    pub(crate) fn whole_name_said(&self, name: &str) -> String {
    pub(crate) fn with_the_hypotheses_of(
    pub(crate) fn with_the_whole(&self, level: Lvl, whole: TmId) -> Cx {
    pub(crate) fn writable(&self, el: &Elab<'_>) -> Vec<Option<Name>> {
    pub(crate) fn writable_at_levels(
    pub(crate) fn writable_in(&self, terms: &Terms) -> Vec<Option<(Name, BinderId)>> {
    pub(crate) fn writable_or_generated_in(
    pub(crate) fn written_briefly(&self, site: Span) -> String {
    pub(crate) fn written_by_a_definition(
    pub(crate) fn written_list(&self) -> WrittenList {
    pub(crate) goals: std::cell::RefCell<GoalsNoted>,
    pub(crate) hovers: std::cell::RefCell<Map<u32, KCxt>>,
    pub(crate) hovers_to_compute:
    pub(crate) in_a_trial: bool,
    pub(crate) in_the_copy: u32,
    pub(crate) leave_fields_open: Set<(u32, crate::ast::TmRef)>,
    pub(crate) named_bare: Option<std::sync::Arc<super::NamedBare>>,
    pub(crate) of_a_line: bool,
    pub(crate) of_an_unfoldable: bool,
    pub(crate) of_jobs: std::cell::RefCell<Map<usize, (KCxt, Vec<u32>)>>,
    pub(crate) opened_in_a_guest: Option<std::sync::Arc<[crate::scope::OpenedHere]>>,
    pub(crate) patterns: std::sync::Arc<[written_out::StandsFor]>,
    pub(crate) patterns_unwritten: Option<ElabError>,
    pub(crate) places_of_goals: Map<usize, (Option<WrittenAt>, WrittenHere)>,
    pub(crate) postponed: Rc<Postponed>,
    pub(crate) printed: bool,
    pub(crate) readings: meta::Readings,
    pub(crate) seeks: bool,
    pub(crate) signature_pis: Set<(usize, TmRef)>,
    pub(crate) stands_by_its_signature: bool,
    pub(crate) unfolds: Option<unfold::Lifts>,
    pub(crate) were_in_hand: Vec<OpaqueFn>,
    pub(super) fn level_legend(&self, p: antt_terms::level::LevelParam) -> meta::LevelLegend {
    pub(super) fn note_term(
    pub(super) fn note_the_goal(
    pub(super) fn shut_in_terms(
    pub(super) fn written_lets(&self, st: &Reader<'_, '_>) -> Vec<(u32, Val)> {
    quoted: [String; 2],
    reach: Reach,
    read: std::cell::OnceCell<WrittenNow>,
    read_back_as_far_as_it_goes(k, st, ty, v, kept, steps).ok()
    read_back_to_show_in(k, st, None, v, kept)
    read_back_to_show_in_steps(k, st, ty, v, kept, SHOWN_STEPS)
    read_back_to_show_naming(k, st, (Some(ty), v), &[], lets, SHOWN_STEPS).ok()
    read_back_to_show_naming(k, st, (ty, v), kept, (None, 0), steps)
    read_in_the_run: BodiesRead,
    restart: bool,
    same_lets: usize,
    scope: crate::live_scope::LiveScope<'g>,
    scope: Option<crate::live_scope::LiveScope<'g>>,
    sealed_met: Vec<DefId>,
    seen: seen::Seen<'a>,
    shared: Rc<AmbientShared>,
    side_jobs: Vec<NfJob>,
    Some(antt_text::copy::TypeHead::Whole(shown, over))
    span: Span,
    spec: &NfSpec,
    spent: std::cell::Cell<u64>,
    st.has_a_share = before;
    st.m.is_made_from(cx.entries(), *its)
    st.reference(v)
    st.within(16 * SHOWN_STEPS, |st| {
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    st: &Reader<'_, '_>,
    st: &Reader<'_, '_>,
    st: &Reader<'_, '_>,
    stack: antt_terms::StackBudget,
    steps: Option<Vec<LiveStep>>,
    steps: u64,
    steps: u64,
    steps: u64,
    steps: u64,
    surface: surface::Surface<Option<(Lvl, Name, Option<TmId>)>>,
    Term(TmId, Lvl),
    termmap::map_nodes(ts, st, t, open, false, &mut |st, under, node| {
    termmap::map_nodes(ts, uncounted, so_far, 0, false, &mut |_, _, node| {
    terms: &Terms,
    the_first_nodes_of(el, so_far, BEGINNING_NODES, false)
    these: crate::elab::shows::matches_sem::given::Hypotheses,
    through_lost: std::cell::Cell<u32>,
    tidied: Option<&'a Tidies<'a>>,
    to_read: Option<read_again::AtAHover<'a>>,
    todo.extend(spec.lets.iter().copied());
    todo.extend(spec.opened.iter().map(|&(value, _)| (value, spec.depth)));
    TokIx,
    ts.for_each_reachable(terms, |_, node| {
    ts: &'a Terms,
    ts: &Terms,
    ty: Option<Val>,
    ty: Option<Val>,
    ty: Option<Val>,
    ty: TmId,
    ty: Val,
    ty: Val,
    ty: Val,
    type Target = AmbientShared;
    Type,
    types_read_for_hovers: std::cell::Cell<u64>,
    use antt_text::copy::TypeHead;
    use antt_values::{Node, Tm as Text};
    use std::cell::Cell;
    v: Val,
    v: Val,
    v: Val,
    v: Val,
    v: Val,
    v: Val,
    value(st, ty, &Cell::new(64))
    value: (TmId, u32, Val),
    value: Val,
    ValueOf(u32),
    values: [Val; 2],
    Vec<determined::Told>,
    Vec<Option<ImplicitBinder>>,
    waiting: Vec<usize>,
    where
    where
    where_arenas: Vec<&'a crate::ast::Ast>,
    while let Form::App(f, args) = st.m.view(head) {
    while let Some(&t) = todo.last() {
    while let Some((t, over)) = todo.pop() {
    while matches!(
    Whole(TmId, Lvl, TypeTold),
    wholes: std::cell::RefCell<Vec<TermFor>>,
    written: &'a WrittenList,
    written: WrittenAs,
    written: WrittenList,
    written: WrittenList,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
    });
    };
    };
    };
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Default)]
#[derive(Clone, Default)]
#[derive(Clone, Default, Debug)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
) -> Option<(antt_terms::syntax::MetaId, usize)> {
) -> Option<antt_text::copy::TypeHead> {
) -> Option<antt_text::copy::TypeHead> {
) -> Option<TmId> {
) -> Option<TmId> {
) -> Option<TmId> {
) -> Option<TmId> {
) -> Option<TmId> {
) -> Result<TmId, TmId> {
) -> Result<TmId, TmId> {
) -> Vec<(Lvl, Name, Telescope)> {
) -> Vec<(TmId, u32)> {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the core has found, shown in words: contexts with their display names, goals, hovers, refusals.
///
///
/// (`antt_text::copy::Variables::telescope`). The list ends at the last function that is found.
/// (A copy is made if some [`Ambient`] kept elsewhere shares that part, whether or not the write changes anything: so a
/// (But `assumed`, an entry per enclosing cofibration split, and the branch inside `k` ARE copied: n nested faces cost n².)
/// (By a loop, as [`WrittenAtALeaf`].)
/// (By a loop: a nest of leaves is as deep as the text nests them, and the drop that Rust generates would recurse along it.)
/// (then only when something printed mentions it or an unnamed binder inside it); hidden binders (those that a match has
/// [`Cx::definition_at`], in a context of `depth` variables with the environment `env`.
/// [`Cx`]'s `written`. A comparison that waits keeps it, beside its [`Reach`], so that a late refusal shows what the text writes as one at the place would.
/// [`NfSpec::types`] for `spec`, whose context is `k`; `lets`: those of its opened names that are `let`s. Each type is read back, which counts steps.
/// [`Postponed::goals`]
/// [`read_back_as_far_as_it_goes`], but that the value of one of `lets` that stands below the context level `below` is written as that `let`'s variable.
/// [`read_back_to_show_in_steps`]; `Err`: the term as far as the steps wrote it out, with what they did not reach left out (`antt_terms::quote::LEFT_OUT`). Such a term is
/// [`read_back_to_show_in`], within `steps` steps in place of [`SHOWN_STEPS`].
/// [`read_back_to_show`] of a term `v : ty`. Read-back is directed by the type, so that a variable that it binds under a λ has its
/// [`read_back_to_show`]'s ([`Reader::quote_to_the_letter`]). So the `steps` that it is granted are the graph's, and the tree can be of any size: of
/// [`read_back_to_show`]; at `ty`, if `v` is a term whose type the caller has ([`read_back_to_show_at`]).
/// [`record_of_a_type`]; and of a type that was a metavariable when its entry was made, and is solved by now: what stands at the head of the solution.
/// [`type_at_sight_of`] of the variables of `k` that `terms`, over `depth` of them, name, if the terms have fields at all.
/// [`WrittenAtALeaf`]'s `hypotheses`.
/// `is_read`: it may be evaluated.
/// `kept` stay folded), or `None` if that takes more than [`SHOWN_STEPS`] steps. Read-back walks a
/// `None` too if something else than an argument is applied to it.
/// `t`, a term under `open` binders more than `k` has, with each part that names a dimension which a face has fixed as it reads in `k`.
/// `Tm::Prf`, and the free variables of the term mean nothing. For a print, which finds the record of a field by it.
/// `truncate` that may have nothing to cut is guarded by a look at the length.)
/// `v` read back to be SHOWN, with definitions folded and solutions read through (of the solved metavariables those in
/// `v`, with each part that stands at several places bound once, if that can be read.
/// A face of what a hole is to extend.
/// A field of a record value: its label, its type at the value, and its position.
/// A function that is being defined, where it is a variable: its level, its name, the context that ends in it, and [`telescope_in_hand`].
/// A function whose name is an ordinary variable while its clauses' bodies are read ([`AmbientShared::opaque_fns`]): the name's token, the variable's level, the signature's implicit
/// A goal left by a hole (spec §7.2): the report's own record, built here.
/// a hole's goal, could cost any number of steps, and the declaration would be told the limit.
/// a nest of ten calls whose implicit arguments hold one another there are 508 nodes, and 590,488 in the tree. It is for a caller all of whose walks
/// A place at which something is to be shown, for [`WrittenHere`]. `cx` may be a comparison's own context.
/// A place in a leaf of a match, kept for what is printed of it when the declaration ends: a goal that is filled in, a blank that was not determined ([`WrittenAt::asking`]).
/// A term for as much of the type `ty` as can be read off its value with nothing computed and no step counted. An argument or a domain that is no type, call or constructor stands as
/// A term that was cut is dropped whole: what is done with a shown term
/// also lists a level metavariable solved to a compound level: a text printed as recorded shows it.
/// An `open` line of a `where` block.
/// An entry of [`Cx`]'s `written`.
/// and what comes after them left out like what the steps did not reach (`antt_terms::quote::LEFT_OUT`, printed "…[not reached]", as in a goal's computed form).
/// anything copied per binder is quadratic in nesting depth, in time and in live memory.
/// asked. Names that are kept live therefore ask again ([`LiveNames::sync`]).
/// beneath it, asks one of these first (matches §20.7a). One of these is for one place.
/// binder has no name; a written `_` does take a surface slot — takes a kernel slot but no
/// binders' ids to the kernel's levels. The two differ because an anonymous surface binder
/// By level, for a print of a term over `cx`, a comparison's own context: the telescope of each of `functions` that is a variable there
/// context or extending it is O(1) and shares what was there — because the rules clone it at
/// current branch, the environment and the variables' types) plus the map from the written
/// displaying, primed); a binder without one is shown by its declared name unless that is `_`
/// does not write it out.
/// Each of `functions` at its level, or at its place among `entries`.
/// evaluates parts of it and looks every metavariable up, and what stands for a part that was left
/// every binder and each enclosing rule holds its own while the body below is elaborated:
/// for the display alone, as [`the_beginning_of`] a type is.
/// How a term that has been read back is tidied ([`tidy::tidy`], in some context).
/// How many solutions have been told.
/// node, each under the context at that node — consecutive nodes share almost all of it. Goal
/// not written as calls. `lets` are shown by their names.
/// Nothing is evaluated and no step is counted. (Cut down, since the term is as large as its grant, and a record with so long a text is printed otherwise
/// of the order the steps came in), fed these facts per binder: a binder with a surface name
/// order it shows them (each kind apart; those that only the printed form brings in, and holes
/// other than `_` is WRITABLE by it until an inner binder takes the name (then it keeps
/// out (`antt_terms::quote::LEFT_OUT`) has no entry.
/// record's terms and no job.
/// records and messages replay a context's whole lineage into a fresh one ([`Self::of`]): the
/// remember the nodes that they have met, or stop at a bound of their own. `names_through`: the definitions whose calls are read through, and
/// same procedure, so a binder reads the same in a hover, a goal and a message.
/// same whatever is noted already; and who reads takes the newest few ([`MOST_PAIRS_READ`]).
/// shared part of a value once for each mention, so with no bound the words for a refusal, or for
/// shown through hidden entries, come last), and the written `_` whose solved values are part of
/// skeleton, the context that ends in the variable, and which explicit position tells each implicit one.
/// so far ([`Cx`]'s `lin`), so that a context descending from the same steps costs only the
/// steps it adds (and the ones it lacks, undone). Hover information is one print per syntax
/// superseded) likewise; a binder named like a global or a module is told apart from it.
/// surface one (spec §3.4 (1)).
/// takes to move them to the next context cheaply: the steps of the context's lineage replayed
/// The [`type_at_sight`] of the variable of `k` at `level`.
/// The beginning of `so_far`, a type as far as a grant of steps wrote it out ([`read_back_as_far_as_it_goes`]): its first [`BEGINNING_NODES`] nodes in the order of the print,
/// The display names of ONE context's binders ([`crate::live_scope::LiveScope`]) and what it
/// The elaboration context: the kernel's typing context (which carries the evaluator at the
/// The entries of a [`WrittenList`] that say something at a place.
/// The goal whose record is filled in when the declaration ends: the number of the goal's job, and the record's names.
/// The metavariable that is the type `ty`, as a context holds it, with how many arguments it stands at: `λ C.` checked against `?B → ℕ` binds `C` at such a type.
/// The naming rule is [`crate::live_scope::LiveScope`]'s (a function of the binders' facts, not
/// The part of [`Ambient`] that is larger and changes seldom.
/// The part of [`Elab`]'s state that says WHERE a term stands, beside its context.
/// the rest is this declaration's and is dropped or harvested when it ends.
/// The scope on which [`LiveStep`]s are taken again.
/// The solution is a term, a λ for each of the metavariable's arguments, so nothing is computed here either. But of such a type the answer hangs on WHEN it is
/// The two parts that grow at every binder, `k` and `surface`, are persistent — cloning the
/// The type `v` read back to be shown as the graph that it is in memory: a node of the store that is met again is written once. Read as a tree the term is to the letter
/// The unsolved metavariables and level metavariables a printed term or type can show, in the
/// throughout: `LiveScope::print_prefixes`.) For the display alone: such a term is copied and printed. None of its metavariables is looked up, and it goes into no
/// type, and a face fires on it. A type needs none of this: its binders state their domains. `lets` are shown by their names.
/// What [`Elab::compute_sides_later_over`] wants for the two sides of a comparison that waited and failed.
/// What [`Elab::parts_wanted`] gives.
/// What [`Elab::shown_together_with`] gives: the two sides, each with what it shows; and of each further value its term and its print, or `None` where antt
/// What a term is in a goal's record ([`WrittenHere::put_in_a_record`]).
/// What is noted at one leaf of a match ([`Cx`]'s `written`). A pair is noted at EVERY recursive call of every text, and a body can hold tens of thousands: so to note one, and to begin a leaf, costs the
/// What is noted for hovers, goals and refusals, shared by all the contexts that come of one root by binding and assuming.
/// What is read and accumulated to word what the core has found of one declaration. Borrowed pieces are the session's;
/// what it shows, for a message's legend ([`Elab::whose`]). [`ShownMetas::note_as_recorded`]
/// What it takes to print the type of an [`Info`] again when its declaration ends: with what has been solved since, and read back ([`Elab::fill_in_hover_types`]).
/// What stands at the head of a type, as a context holds it: a declared record, or a definition at arguments.
/// What the text at one place writes for what it cannot write, worked out only as far as the terms that are shown there need it. Every print of a term that stands at the place, further out or
/// What the text writes for a value ([`Cx`]'s `written`).
/// Whether `function` is a variable of `cx`, a comparison's own context.
/// — exactly the domain of the arrow sugar `A → B` and an unnamed `×` component, whose AST
fn definition_in(st: &Reader<'_, '_>, env: Env, depth: u32, lvl: u32) -> Option<Val> {
fn is_a_variable_of((.., its, _): &FunctionInHand, st: &Reader<'_, '_>, cx: &KCxt) -> bool {
fn placed(
fn read_back_a_graph_to_show(
fn read_back_as_far_as_it_goes(
fn read_back_to_show_at(
fn read_back_to_show_in(
fn read_back_to_show_in_steps(
fn read_back_to_show_naming(
fn telescopes_in(functions: &[FunctionInHand], st: &Reader<'_, '_>, cx: &KCxt) -> Vec<Telescope> {
fn the_beginning_of(el: &Elab<'_>, so_far: TmId) -> TmId {
fn the_first_nodes_of(el: &Elab<'_>, so_far: TmId, most: usize, is_read: bool) -> TmId {
fn the_metavariable_that_is_a_type(
fn type_at_sight(st: &Reader<'_, '_>, ty: Val) -> Option<TmId> {
fn type_at_sight_of(
fn types_at_sight(k: &KCxt, st: &Reader<'_, '_>, terms: &[TmId], depth: u32) -> TypesAtSight {
fn types_named_by(
fn under_the_faces(k: &KCxt, st: &mut Reader<'_, '_>, (t, open): (TmId, u32)) -> TmId {
fn with_its_sharing(k: &KCxt, st: &mut Reader<'_, '_>, v: Val) -> Option<TmId> {
impl Cx {
impl Cx {
impl Cx {
impl Cx {
impl Cx {
impl Drop for HypothesesAbove {
impl Drop for WrittenAtALeaf {
impl InARecord {
impl ShownMetas {
impl std::ops::Deref for Ambient {
impl std::ops::DerefMut for Ambient {
impl WrittenAt {
impl WrittenAtALeaf {
impl WrittenFor {
impl WrittenHere {
impl<'a> Elab<'a> {
impl<'a> Elab<'a> {
impl<'a> Elab<'a> {
impl<'g> Again<'g> {
impl<'g> LiveNames<'g> {
mod call_words;
mod lookup;
mod patterns;
mod shown_as_variables;
mod suggests;
mod tactic;
pub enum FaceIs {
pub struct Ambient {
pub struct AmbientShared {
pub struct Cx {
pub struct Elab<'a> {
pub struct PFace {
pub struct Postponed {
pub struct ShownMetas {
pub struct WrittenHere {
pub type OpaqueFn = (
pub use crate::report::Goal;
pub(crate) enum InARecord {
pub(crate) enum WrittenAs {
pub(crate) fn at_sight(st: &Reader<'_, '_>, v: Val) -> AtSight {
pub(crate) fn read_back_to_show(
pub(crate) fn record_of_a_type(st: &Reader<'_, '_>, ty: Val) -> Option<antt_text::copy::TypeHead> {
pub(crate) fn record_of_a_type_by_now(
pub(crate) fn solutions(el: &Elab<'_>) -> u64 {
pub(crate) mod blanks_bound_once;
pub(crate) mod cubical;
pub(crate) mod decl;
pub(crate) mod kcx;
pub(crate) mod lift;
pub(crate) mod matches_sem;
pub(crate) mod meta;
pub(crate) mod read_again;
pub(crate) mod refused;
pub(crate) mod shown_helpers;
pub(crate) mod term;
pub(crate) mod tidy;
pub(crate) mod told;
pub(crate) mod unfold;
pub(crate) mod unify;
pub(crate) mod written_out;
pub(crate) struct LiveNames<'g> {
pub(crate) struct WrittenAt {
pub(crate) struct WrittenAtALeaf {
pub(crate) struct WrittenFor {
pub(crate) type ShownWith = ([(Part, ShownMetas); 2], Vec<Option<(TmId, Part)>>);
pub(crate) type WrittenList = Rc<WrittenAtALeaf>;
pub(crate) use kcx::{Env, KCxt, Lvl, Reader, Theory, Val, View, view, view_unless_defined};
pub(crate) use super::*;
struct Again<'g> {
struct Asking<'a> {
struct HypothesesAbove {
struct Later {
struct NotedHere {
struct OpenedInAClause {
struct PrintedEarly<'a> {
type AtTheEnd<'a> = (usize, &'a ContextNames);
type FieldAt = (Name, Val, usize);
type FunctionInHand = (Lvl, Name, antt_values::Cx, Telescope);
type GoalsNoted = std::collections::BTreeMap<(u32, u32), (Cx, Val)>;
type PartsWanted = (std::sync::Arc<str>, Vec<(usize, Val)>);
type Tidies<'a> = dyn Fn(&mut Reader<'_, '_>, TmId) -> TmId + 'a;
use antt_terms::level::{Level as KLevel, LevelParam};
use antt_terms::syntax::{DataId, DefId, Name, RecordId, SortRef, Terms, Tm, TmId};
use crate::ast::{self, ArgLabel, Ast, BinderId, GlobalId, ImplicitBinder, TmRef};
use crate::hash::{Map, Set};
use crate::message::{Part, Parts};
use crate::report::{Entry, EntryKind, Face, Note, NoteKind, Shown};
use crate::span::Span;
use crate::token::{TokIx, Tokens};
use crate::values::lets::{ByPlaces, LetsHere, Variables};
use error::{EResult, ElabError, ElabErrorKind};
use kcx::*;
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
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
