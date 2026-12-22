





































































































                                    todo.extend(doms.iter().chain(indices))
                                Field::Ext(ty) => todo.push(*ty),
                                Field::Rec { doms, indices, .. } => {
                                || self.holds_the_constructor(c.terms[1], row.kernel))
                                }
                            && (cons.len() == 1
                            && takes(self, sort) > shared
                            (self.kept_by_its_twin(g)).or_else(|| self.used_by_a_shorthand(g)) =>
                            match field {
                            shared = takes(self, sort);
                            }
                        "the short form of this abbreviation differs from what is written",
                        && ![".@call-", ".@where."].iter().any(|it| name.contains(it));
                        && let Some(kept) =
                        &Made::Abbrev.below(&whole),
                        .expect("it names what is kept")
                        .filter(|&&it| !matches!(self.m.node(it), Node::Star));
                        .iter()
                        _ => Vec::new(),
                        all.extend((private || shut).then_some(ty));
                        at,
                        at,
                        Body::Defined(own),
                        for field in &con.fields {
                        if let Kind::Con { sort } = row.kind
                        let kind = (self.looks.field(id, k)).map(|g| self.looks.row(g).kind);
                        let row = self.looks.row(g);
                        let shut = matches!(kind, Some(Kind::Field { public: false, .. }));
                        let ty = self.eval(top, ty);
                        matches!(self.m.is_read(0, ty), Reads::One | Reads::AtMostOne)
                        moved(self, self.m.terms.children(pis[k])[0], k, to),
                        Reads::One | Reads::AtMostOne => lacks,
                        Role::Twin,
                        self.m.terms.binder(pis[k]),
                        self.note(at, NoteKind::UnfoldsNothing, vec![item]);
                        terms.push(self.block_parameter(cx, k, Place::default()).ok()?.0.tm);
                        todo.extend(&con.indices);
                        todo.push(ty);
                        ty,
                        {
                        }
                        }
                    && !self.put_question(About::Dropped, &[], asked, at)?
                    && (self.needs_to_show(&[ty], &[], Held::NONE, known)).is_empty()
                    && helpers.insert(d)
                    && let DeclKind::Function { ty, clauses } = tree[d].kind
                    && {
                    &Made::Unfolding.below(&whole),
                    (el.m.renamed(t, [from as u32, to as u32], &new))
                    (self.looks.row(g).kernel, self.looks.row(g).private)
                    (tree[faces].iter()).for_each(|it| variables_of(tree, it.cof, &mut vars));
                    (tree[tubes].iter()).for_each(|it| variables_of(tree, it.cof, &mut vars));
                    ));
                    );
                    )?
                    ..
                    ..goal
                    ..inside
                    ..it
                    .0,
                    .1;
                    .is_some()
                    .put_own(
                    .row_of(Kernel::Def(self.m.outer_id(d.0).1))
                    // (what antt made has the types of what it was made for, but for a call's term and a `where` function, which are parts of a body)
                    all.extend((private || made).then_some(ty));
                    all.extend(matches!(tree[t], Text::Unfold(..)).then_some(t))
                    all.extend(self.m.greatest(face));
                    all.extend(todo[from..].iter().filter(|_| private));
                    all.extend(waits);
                    all.push((self.m.def_id(id), g));
                    at,
                    Body::Defined(body),
                    el.leave_undone(cx, e, waits)?
                    el.open_in_value(el.m.row(b).ty, &mut goals);
                    faces,
                    false => any |= !inside,
                    for &g in &tree[cons] {
                    for (k, &ty) in (0..).zip(&self.m.record(r).fields) {
                    for con in &data.cons {
                    for k in kept {
                    found.extend(given.eq(theirs).then_some(e));
                    if by.steps.is_empty()
                    if row.axiom || !self.looks.stands_by_its_signature(id) {
                    lams.push(depth);
                    let (ty, body) = (self.m.type_text(e), self.m.body_text(e, under));
                    let (x, dom) = (
                    let binder = self.binder_for(dom);
                    let d = self.m.def_id(id);
                    let data = self.m.data(data);
                    let face = self.m.face_of(d);
                    let given = args
                    let given = given.map(|&it| self.m.terms.var(it));
                    let l = self.m.level_param(p);
                    let made = row.is_none()
                    let name = self.looks.name_of(Ref(Table::Def, id));
                    let new = |l: u32| Some(kept.binary_search(&(l as usize)).ok()? as u32);
                    let on = self.cause_of(on);
                    let theirs = lams.iter().map(|level| Some(depth - 1 - level));
                    let ty = self.eval(cx, form.ty);
                    let under = row.map_or_else(|| self.m.face_of(e), |_| open);
                    let waits = !el.sketch && el.waits_for_no_call(e, &[ty, tm]);
                    let x = self.m.name("ψ");
                    needs.push(it);
                    out.tm
                    own = self.m.out().lam(x, binder, own);
                    passes: by,
                    return Err(DependsOnUnadmitted::UnfoldingOfIt { item }.at(at));
                    return Err(Finding::internal(
                    return Err(Scope::UnfoldingOfWhatDoesNotUnfoldHere { definition: item }.at(at));
                    return Err(self.read_again_while_open(t, on, again));
                    return Err(self.read_again_while_open(t, on, ReadAgain::ForEachName));
                    return false;
                    return false;
                    return match self.m.is_read(cx.depth(), ty) {
                    return true;
                    return true;
                    Role::HolderOfAForm,
                    self.all_open(built, &mut all);
                    self.form_is_read(cx, e, (psi, ty, tm, bounded), universe)?,
                    self.lifts.calls_that_wait[k].2 = Some(since)
                    self.m.out().pi(x, proofs, t)
                    self.m.type_text(d);
                    self.mk(Node::InS(out.tm))
                    self.open_in_value(v, &mut open)
                    self.open_of_level(l, &mut open);
                    self.waits_for(b)
                    shared = all;
                    shared = shared.max(takes(self, g));
                    Some(on)
                    sort,
                    sort: g,
                    terms.extend(both.map(|it| self.m.weaken(it, cx.k)));
                    terms.push(var(self, l));
                    texts.extend(tree[clauses].iter().map(|it| it.body).chain([ty]));
                    through: it.through.or(row),
                    todo.extend(body.into_iter().chain([ty]));
                    todo.extend(data.sorts.iter().flat_map(|it| &it.indices));
                    todo.extend(fields.iter().map(|&it| (it, depth, lams.clone(), true)));
                    todo.extend(tree[all].iter().map(|it| it.1));
                    todo.push((it, depth + 1, lams, field));
                    true => found.push(l),
                    ty = self.m.out().pi(x, dom, ty);
                    ty,
                    ty,
                    Vec::from_iter(kept.iter().map(|&k| self.mk(Node::Var((n - 1 - k) as u32))));
                    want,
                    want: true,
                    || self.is_twin(d)
                    }
                    }
                    }
                    }
                    }
                    }
                    };
                !el.tree[it.d].private && el.names_what_is_hidden(own, &mut Set::default())
                "an `unfold … in` was read as another term the second time",
                && it == form
                && self.forms_are_strict_fields(d, all, &mut known);
                (_, Some((_, Some(g)))) => named.push(g),
                (_, Some((built, waits))) => {
                (Node::Def(e, _), Some(_)) => todo.extend(self.m.body_text(e, Held::NONE)),
                (self.m).hold_always(antt_values::hold::Held::Unfolds([call, written, it.ty]));
                (self.m.greatest(face)).all(|p| self.m.symbol_holds(open, p))
                (self.m.node(constant), self.tree[text])
                (Some(parts), _) => parts.into_iter().for_each(|t| self.all_open(t, &mut all)),
                ))
                )?
                ..Need::never(g)
                .1;
                .all(|&c| self.is_shorthand(c, left, met.as_deref_mut()))
                .children(t)
                .filter_map(|on| self.left_open_by(on, since)),
                .first_in_term(tm)
                .flatten();
                .free_in(computed)
                .into_iter()
                .iter()
                .m
                .map(|it| it.map_or_else(On::Level, On::Blank));
                .map(|x| there.depth() - 1 - x)
                .put_own(
                .then(|| self.m.body_text(d, antt_values::Held::NONE))
                // (a look-up finds for each name what it finds for the first)
                // (the kernel is asked unless the call unfolds to the very text)
                [(ty, false), (body, true)].map(|(t, lam)| self.under_symbols(&inside, t, lam));
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                _ => open.push(on),
                _ => return Err(Scope::UnfoldingOfNoDefinition { item }.at(at)),
                _ => return Some(on),
                _ => self.its_last_word(g, Ending::Text)?,
                _ => todo.extend(beneath_plain_binders(tree, t)),
                _ => {
                _ => {}
                _ => {}
                _ => {}
                _ => {}
                _ => {}
                _ if !waits || self.has_a_hole(t) || self.sketch && self.is_left_to_a_hole(on) => {}
                _ if let Some(waits) = looks => all.extend(waits),
                _ if self.born_before(since, on) || seen.contains(&on) => {}
                _ if self.born_before(since, on) || self.hangs_on_a_hole(on) => {}
                _ if self.sketch || !all && again.is_none() => {}
                _ if t == form.text => {
                all
                ArgPat::Explicit(p) | ArgPat::Named(_, p) => takes_nothing_apart(tree, p),
                ArgPat::PassedOver { .. } => false,
                at,
                AtTheEnd::Refused(again, _) if !self.tells_its_type(g) => {
                AtTheEnd::Refused(ReadAgain::InEachCase, true)
                AtTheEnd::Refused(ReadAgain::InEachCase, true)
                AtTheEnd::Refused(ReadAgain::OnEachSide, true)
                body,
                body,
                by_a_form: row.is_none(),
                computed = self.computed_reading(there.k, value, ty).ok()?;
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
                Def(e, _) if let Some(it) = self.m.body_text(e, Held::NONE) => it,
                el.hangs_on_a_hole(on) || goals.contains(&on) && el.is_left_to_a_hole(on)
                Entry::Var | Entry::Dim | Entry::Cof
                Err(NotYetSupported::CallInATypeGivesTwoTerms { tactic }.at(self.tree.at(t)))
                Err(Unclosed::Open(on)) if !matches!(on, On::Blank(b) if el.role(b) == Blanks::Hole) => {
                false => return el.lift_form(cx, form, goal),
                false => {
                false if ended => {
                fields.contains(&e)
                for (to, &k) in kept.iter().enumerate().rev() {
                Goal {
                Goal {
                if !is_met && met.insert((it.symbol, it.hidden)) {
                if (self.m.greatest(face)).all(|p| self.m.symbol_holds(known.open, p)) {
                if el.is_open(b) && el.role(b) == Blanks::Hole {
                if let (Kernel::Sealed(id), false) =
                if let Text::Where(d) = tree[t]
                if self.find_text(stated, |t| t == text).is_some() {
                if self.items.withdrawn.contains_key(&e) {
                if self.m.instantiate(short, &args) != text
                if self.m.is_made_from(cx.k, self.m.outer(there.k, l + 1)) {
                if self.sketch && self.beside_a_hole(on, [form.ty, form.tm]) =>
                in_a_block: all.len() > 1,
                inner,
                inner,
                it => return matches!(it, Type(_)),
                k,
                Kernel::Def(id) if row.kind == Kind::Def => {
                Kernel::Sealed(_) if !row.unfoldable && !self.looks.at_home(g) => {
                Kernel::Sealed(id) => {
                Kernel::Symbol(id) => all.push(self.m.symbol_id(id)),
                Kernel::Unadmitted => {
                known.forms += a_form;
                known.forms -= a_form;
                known.needs.insert(e, its);
                let (ty, bounded) = (self.bounded_by(ty, &faces), !faces.is_empty());
                let (ty, top) = (self.m.type_text(e), self.empty_cx());
                let (ty, universe) = (self.mk(Node::Type(l)), self.m.universe_at(l));
                let [mut ty, mut own] = [ty, own].map(|t| moved(self, t, n, kept.len()));
                let args =
                let args = antt_values::data::spine(self.m.terms, inner).1;
                let asked = Question::Equal(call, written, it.ty);
                let call = (lams.iter().rev()).fold(call, |t, &lam| self.m.out().remake(lam, &[t]));
                let call = self.m.out().app(twin, &args);
                let clause = self.m.clause(it.clause);
                let e = self.m.def_id(id);
                let e = self.m.def_id(id);
                let face = self.m.face_of(e);
                let face = self.m.face_of(e);
                let face = self.m.face_of(e);
                let face = self.m.held_of(Vec::from_iter(self.m.greatest(face)));
                let faces = self.met_in_other_branches(cx, e, universe)?;
                let hidden = row.is_none_or(|g| self.looks.row(g).private);
                let inner = self.beneath(call, n).1;
                let is_met = it.symbol.is_some_and(|p| self.m.symbol_holds(held, p));
                let its = self.needs_to_unfold(e, row, known);
                let kept = Vec::from_iter((0..n).filter(|&k| used[k]));
                let live = t == text || !self.never_holds(t);
                let mentions = crate::told::meta(on);
                let moved = |el: &mut Self, t, from: usize, to: usize| {
                let mut all = Vec::new();
                let Node::Def(e, _) = self.m.node(it) else {
                let p = self.m.symbol_id(id);
                let row = known.types.then(|| self.named_here(t)).flatten();
                let row = row.and_then(|it| it.1);
                let row = row.filter(|_| !self.looks.name_of(Ref(Table::Def, id)).contains(".@"));
                let short = self.beneath(own, kept.len()).1;
                let tactic = Thing::Item(self.tree[call].tactic);
                let text = own;
                let tm = if bounded {
                let twin = self
                let value = self.eval(there, computed);
                let within = self.needs_to_show(&[body], &[], face, known);
                let written = std::mem::replace(&mut body, call);
                live
                match self.m.is_made_from(cx.k, self.m.outer(there.k, l + 1)) {
                named = Some(self.matches.outside(case));
                named.extend(self.tree[list].iter().map(|it| it.item));
                names.extend(live.then_some(t));
                needs.extend(row.filter(|&g| self.looks.row(g).private).map(Need::never));
                needs.extend(within.into_iter().map(|it| Need {
                needs.push(Need::never(g));
                needs.retain(|it| met.symbol.is_some() && it.symbol != met.symbol);
                needs.retain(|need| need.hidden != it.hidden);
                Node::Data(data, ..) => {
                Node::Def(e, _) => {
                Node::Def(e, _) if field => {
                Node::Lam(Binder::Term, it) if args.is_empty() => {
                Node::Let(.., it) if args.is_empty() => todo.push((it, depth + 1, lams, field)),
                Node::Rec(_, fields) => {
                Node::Record(r, _) => {
                Node::The(_, it) if args.is_empty() => todo.push((it, depth, lams, field)),
                None => self.looks.sealed_by(self.m.outer_id(p.0).1),
                Ok((
                Ok(())
                On::Blank(b) => self.behind(b).zip(self.waits_for(b)),
                On::Blank(b) if let Some(v) = self.m.solution(b) => {
                On::Blank(b) if self.role(b) == Blanks::Dropped => {}
                On::Blank(b) if self.role(b) == Blanks::Instance || call(self, b) => {
                On::Blank(g) if let Some(k) = find(self, g) => {
                On::Level(p) => {
                open.into_iter().find(|&it| !self.born_before(since, it))?,
                phi = self.m.cof_and(phi, clause);
                Pi(_, it) | Let(.., it) | Lam(_, it) | App(it, _) | The(_, it) => it,
                return Err(CannotInfer::UnfoldInMentionsSomethingOpen { mentions }.at(at));
                return Err(Finding::new(self.tree[d].name.at, Matter::BySession(k)));
                return Err(NotYetSupported::UnfoldInReadMoreThanOnce.at(self.tree.at(e)));
                return None;
                return None;
                return Ok(c);
                return Ok(self.blank(cx, goal, at, BlankOrigin::Hole, Blanks::Hole).1);
                self.free_in(dom)
                self.lifts.forms.twice.push((cx, text, [a, b]));
                self.looks
                self.m.entry_at(cx.k, l),
                self.m.meter.walk(1);
                self.m.symbol_holds(face, p)
                self.m.symbol_holds(open, p)
                self.put_own(Role::Declared, &whole, ty, Body::Sealed, at)?
                Some(g) => vec![g],
                Some(it) if let Some(both) = it.written(self.m, cx.k) => {
                Some(Named::Level(l)) => terms.push(var(self, l)),
                sort: binder_sort(sort),
                symbol: Some(p),
                syntax::Dim::Var(x) => Some(x),
                t = on;
                Text::Con(cons) => {
                Text::Ext(_, _, faces) | Text::Sub(_, faces) | Text::Sys(faces) => {
                Text::Global(..) | Text::Derived { .. } | Text::Sibling(_) | Text::OwnCon(..) => {
                Text::Global(g, by)
                Text::Global(g, by)
                Text::Hcom { tubes, .. } | Text::Com { tubes, .. } => {
                Text::Prf(it) | Text::Cof(it) => variables_of(tree, it, &mut vars),
                Text::RecordLit(all) | Text::RecordUpdate(_, all) => {
                Text::Tuple(all) => todo.extend(&tree[all]),
                Text::Var(x) => vars.push(x),
                tree.parts_first_in(text, &mut seen, |t| {
                true => el.owe_term(inner, [tm, ty], at, true),
                true => self.m.out().lam(Name(0), Binder::Proof(phi), t),
                unfolded.extend(hidden.then_some((e, row)));
                used[k - 1 - x as usize] = true;
                Vec::from_iter(self.looks.row_of(Kernel::Sealed(self.m.outer_id(d.0).1)))
                Vec::from_iter(tree[clauses].iter().map(|c| c.body).chain([ty]))
                Vec::new()
                {
                {
                {
                {
                | Text::Derived {
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                } if by.steps.is_empty() => {
                }));
                });
                },
                },
                };
                };
                };
            && !(root.private || self.looks.is_built())
            && !self.has_a_hole_on_its_line(tree.root());
            && it.unfolding.is_empty()
            && self.find_text(t, |it| !names(self.tree[it])).is_none()
            && self.now.in_a_type
            && self.waits_for(g).is_none_or(|it| !it.is_empty())
            && terms
            && tree[clauses].iter().all(short)
            (known.needs, known.types) = (Map::default(), true);
            (None, Some(g)) if !(a_type || self.looks.stands_by_its_signature(id)) => {
            (open.iter()).all(|&on| {
            (owed && clause.pats.is_none_or(|all| tree[all].iter().all(plain))).then_some(())?;
            (self.told.in_hand).filter(|_| !plain || here.header != 0 || self.now.in_a_type)
            (self.tree[d].kind, d == self.tree.root())
            (self.tree[t], out.val.some().map(|v| self.m.view(v)))
            (short && !self.is_short(own) && !hides(self)).then(|| self.uses_of(n, ty, body))?;
            (Some(body), _) => {
            )
            )
            ))
            ),
            ),
            )?;
            ..goal
            .1;
            .all(|(it, text)| {
            .at(self.tree.at(e))),
            .clone()
            .constants
            .filter(|_| !lacks.is_empty());
            .for_each(|x| used[n - 1 - x as usize] = true);
            .forms
            .into_iter()
            .iter()
            .map(move |(first, _)| (first.text, cx.depth() - first.cx.depth()))
            .map(|it| it[0])
            .put_own(Role::Holder, &Made::Unfolding.below(&whole), ty, body, at)?
            .reduce(|a, b| self.mk(Node::Or(a, b)))
            .value_with_strict_fields()
            // (a typed binder's annotation)
            // (if the type of one is still open, the seal refuses the form)
            // (once a term is computed, the type that a `let` or an ascription states is gone)
            // (the arguments of helpers are asked about as they are written, before they are put in)
            // (the body of a `where` function is a text of its own in each copy)
            // (what antt fills in from such a type passes as the type does)
            // (what is not lifted beside a hole joins nothing)
            // (whatever lets others assume the line has to meet what the line itself needs, by the check of the text too)
            // (which constant bounds which goes by the text's order)
            // (with no row it is the constant of a form, which others can open where they can assume its symbols)
            _ => (here.again != 0 || here.header != 0).then_some(ReadAgain::ForEachName),
            _ => Err(ExpectedType::UnfoldInOfNoType {
            _ => false,
            _ => false,
            _ => None,
            _ => Ok(()),
            _ => Ok(()),
            _ => return Err(NotYetSupported::UnfoldInUsesARecursiveCall.at(at)),
            _ => return None,
            _ => return None,
            _ => self.calls_a_tactic(t),
            _ => true,
            _ => Vec::new(),
            _ => Vec::new(),
            _ => {}
            _ if !self.now.in_a_type => return,
            _ if copies && here.case != 0 && here.declared_type => {
            _ if copies && here.case != here.case_outside => {
            _ if copies && self.first_branch(cx).is_some() => {
            _ if here.header != 0 || declares(self.tree[here.decl].kind) => AtTheEnd::Speaks,
            _ if psi.is_empty() => Ok((out, sort)),
            _ if self.now.in_a_branch => AtTheEnd::Refused(ReadAgain::OnEachSide, false),
            again,
            again: again.unwrap_or(ReadAgain::ForEachName),
            all = (texts.map(of).find(|it| it.contains(&e))).unwrap_or(all);
            all.find(|it| on == On::Blank(it.0)).map(|it| it.1)
            all.push([self.quote(cx, phi), tm]);
            all.retain(|&t| t == e || !forms.idle.contains(&t));
            body = body.map(|t| self.m.out().lam(Name(0), Binder::Proof(psi), t));
            bounded,
            by_a_form: false,
            by_a_form: it.by_a_form,
            cx,
            data: m.outer_id(d.0).1,
            declared: Thing::Decl(d),
            DeclKind::Function { ty, clauses } => {
            el.m.out().app(f, &args)
            Err(Unclosed::Open(on))
            Err(Unclosed::Open(on)) => Err(Unclosed::Open(on)),
            Err(Unclosed::Open(on)) => {
            faces: 0,
            false => match el.closing(inner, &[], &[ty, tm], false) {
            false => self.check(
            false => self.these_end(self.lifts.end_with_their_type.len() - 1, true),
            false => self.until_these_end(!goes_on, read),
            false => t,
            Finding::internal(
            for &it in &known.needs[&e] {
            for &t in &names[from..] {
            for b in (since.blanks..el.mark().blanks).map(BlankId) {
            for g in sealed {
            for it in self.needs_to_show(&types, &[], Held::NONE, &mut known) {
            for it in Vec::from_iter(self.assumed(was)) {
            for l in self
            for l in self.free_in(tm).into_iter().map(|x| there.depth() - 1 - x) {
            for met in self.needs_to_show(&[], &opened, Held::NONE, &mut known) {
            for x in if used[k] {
            form.parameters = self.parameters_of_a_field(cx, form, &c);
            forms.numbers.extend(all.into_iter().map(|t| (t, false)));
            forms: 0,
            hidden,
            hidden: Thing::Item(it.hidden),
            holder = self.m.out().app(holder, &[star]);
            holder,
            if !(before && alike) || self.is_subtype(ty) || self.partial(ty).is_some() {
            if !(free || listed.is_empty()) {
            if !known.needs.contains_key(&e) {
            if !seen.insert((t, depth, lams.len(), field)) {
            if form.parameters.is_empty() {
            if its.assumed < since || its.case != own.case {
            if let (Node::Def(it, _), Text::Unfold(list, _)) =
            if let Some((_, row)) = self.named_here(t) {
            if read {
            if sealed.is_empty() || self.others_unfold(&sealed) {
            if self.branches(phi).is_empty() || open.is_some_and(|on| self.hangs_on_a_hole(on)) {
            if self.is_short(own) && !hides(self) {
            if self.m.symbol_holds(known.open, p) {
            if self.m.terms.flags(t) & antt_values::SYM == 0 || !seen.insert(t) {
            if self.m.terms.flags(t) & antt_values::SYM == 0 || !seen.insert(t) {
            if self.m.terms.flags(t) & antt_values::SYM == 0 || !seen.insert(t) {
            in_a_block: false,
            in_a_block: it.in_a_block,
            in_the_signature: line.is_none(),
            inner = self.outside_the_clause(inner);
            it => self.support([cx, inner], &mut form, (at, it.is_ok()))?,
            Kernel::Con(Con { data, con })
            Kernel::Def(id) => (Table::Def, id),
            Kernel::Record(id) => (Table::Record, id),
            Kernel::Sealed(
            Kernel::Sealed(id) => {
            Kernel::Sealed(id) if self.others_unfold(&[g]) => {
            Kernel::Sort(it) => (Table::Data, it.data),
            Kernel::Symbol(id) => {
            let ((on, .., again), mut open) = (self.lifts.unsaid[k], Vec::new());
            let ((pis, ty), (lams, own)) = (self.beneath(it.ty, n), self.beneath(body, n));
            let (data, con) = (m.outer_id(c.data.0).1, c.at);
            let (head, args) = antt_values::data::spine(self.m.terms, t);
            let (its, own) = (self.ambient(was), self.ambient(cx));
            let (private, from) = (row.is_some_and(|g| self.looks.row(g).private), todo.len());
            let (row, item) = (self.looks.row(g), Thing::Item(g));
            let (there, tm) = self.lifts.forms.found[k];
            let (tm, inside) = (self.m.zonk(there.k, tm), self.m.is_made_from(there.k, cx.k));
            let (ty, want, faces) = (self.eval(inner, ty), true, 0);
            let (x, proofs) = (self.m.name("ψ"), self.mk(Node::PrfSort(psi)));
            let [clause] = &tree[clauses] else {
            let [ty, body] =
            let again = self.check(
            let alike = was.depth() == cx.depth() && self.named_alike(was, cx);
            let all = match row {
            let args = [&vec![star; stars], &c.args[..]].concat();
            let before = branches(was).iter().rev().lt(branches(cx).iter().rev());
            let behind = match on {
            let body = open
            let body = self.lam_over(&c, tm);
            let branches = |cx| Vec::from_iter(self.assumed(cx).map(|it| it.branch));
            let c = m.con_ref(c);
            let c = self.closing_with(cx, &[], &terms, (false, true), &|_| false, &[])?;
            let data = |m: &mut _| crate::is_plainly_data(m, inner.k, whole);
            let DeclKind::Function { clauses, .. } = root.kind else {
            let dom = self.m.terms.children(pis[k])[0];
            let ended = last && el.has_ended_before(cx, e) && !el.has_a_hole(e);
            let first = all.iter().min_by_key(|g| self.looks.row(**g).private);
            let free = listed.iter().all(|&g| self.others_unfold(&[g]))
            let from = names.len();
            let hides = |el: &mut Self| {
            let holder = self
            let inner = self.in_a_form(cx, &psi);
            let inner = self.outside_the_clause(inner);
            let inner = self.unfolding(cx, &form.psi);
            let last = when == When::Last;
            let looks = looks.filter(|it| !it.is_empty());
            let looks = match on {
            let mut all = el.lifts.forms_that_wait.iter();
            let mut computed = self.m.zonk(there.k, tm);
            let mut goals = Vec::new();
            let mut named = self.named(cx, x);
            let mut phi = Val::TOP;
            let mut seen = vec![false; tree.tms()];
            let mut t = clause.body;
            let mut terms = vec![ty, plain];
            let n = used.len();
            let near = Vec::from_iter(all.iter().chain(own).copied().chain(line.map(|it| it.2)));
            let Node::Def(e, _) = self.m.node(t) else {
            let of = |text| {
            let on = self.cause_of(On::Blank(g));
            let open = !self.m.is_sealed(d);
            let open = el.lacks_a_term(tm) || el.m.first_in_term(ty).is_some();
            let open = self
            let opened = self.opened_for_others(symbols);
            let out = self.hold_to_its_unfolding(inner, e, first, out.val, None)?;
            let out = self.meet(cx, e, out, ty, goal)?;
            let owed = last && el.holds_a_call_with_no_term(&[ty, tm]);
            let owed = self.owed_so_far();
            let phi = self.mk(Node::Sym(p));
            let plain = |it: &ArgPat| match *it {
            let proofs = self.mk(Node::PrfSort(phi));
            let sealed = self.looks.sealed_by(self.m.outer_id(p.0).1);
            let shut = first.filter(|_| row.is_some() || !self.others_unfold(&all));
            let shut = shut.filter(|_| row.is_some() || !self.names_what_opens(e, p));
            let Some((id, row)) = self.named_here(t) else {
            let star = self.mk(Node::Star);
            let stated = matches!(self.m.node(t), Node::Let(..) | Node::The(..));
            let ty = self.quote(cx, goal.ty);
            let types = [own, &self.types_not_held(near, &opened, known.open)].concat();
            let variable = self.named_at(cx, l);
            let waits = self.is_open(g) && self.role(g) == Blanks::StandIn;
            let whole = self.eval(inner, goal);
            let wider = self.closing_with(cx, &[], &terms, (false, true), &|_| false, &[]);
            listed.retain(|&g| !(added && self.opens_under(g, known.open)));
            match (form(self, on), behind) {
            match (self.m.node(t), self.named_here(t)) {
            match end {
            match lam {
            match named {
            match on {
            match on {
            match owed && !(ended && open) {
            match row.kernel {
            match self.m.node(head) {
            match self.m.node(t) {
            match tree[t] {
            match tree[t] {
            matches!(
            matches!(it, Call(_) | Var(_) | Global(..) | Tuple(_) | Back(_))
            may_go_on_the_line: it.symbol.is_some() && (for_others || !symbols.is_empty()),
            move |at: u32| Some(self.lifts.forms.again[(at > since).then(|| at - 1)? as usize]);
            needs.extend(shut.map(|&g| Need {
            needs: Map::default(),
            Node::Coe(_) | Node::FCoe(_) | Node::TCoe(..) => false,
            Node::Def(d, _) => {
            Node::Elim(..) | Node::Ext(..) | Node::ExtLam(_) => false,
            Node::HCom(_, [_, ..]) | Node::Cap(_, [_, ..]) | Node::Box(_, [_, ..]) => false,
            Node::Let(_, x, _) => terms.var(x) == Some(0) && terms.binder(t) == Name(0),
            None
            None => Ok(()),
            None => Ok(()),
            None => Ok(()),
            None => Ok(call.is_some()),
            None => return false,
            Ok(c) if !self.recursion_around(cx).iter().any(|&l| c.keeps(l)) => c,
            Ok(el.for_no_term(cx, e, goal))
            Ok(wider.unwrap_or(c))
            open,
            open,
            open.into_iter()
            open.is_empty() || self.sketch && self.makes_a_term(text).is_some() && theirs(self);
            open: crate::told::meta(open),
            open: self.m.held_of(symbols.to_vec()),
            parameters: Vec::new(),
            phi = here.iter().rev().fold(phi, |phi, &s| self.m.subst(phi, s));
            psi,
            return body.is_none_or(|body| self.names_what_is_hidden(body, seen));
            return cx;
            return cx;
            return cx;
            return Err(NotYetSupported::UnfoldInOutsideADefinition.at(self.tree.at(e)));
            return Err(NotYetSupported::UnfoldInReadMoreThanOnce.at(self.tree.at(e)));
            return Err(NotYetSupported::UnfoldInTakesAnIdleVariable { variable }.at(at));
            return Err(self.is_unsaid(it));
            return Err(self.read_again_while_open(t, open, ReadAgain::ForEachName));
            return false;
            return false;
            return false;
            return if a_type { Vec::new() } else { needs };
            return known;
            return None;
            return None;
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok((out, sort));
            return Ok(cx);
            return Ok(None);
            return Ok(Vec::new());
            return self.check(cx, body, goal);
            return self.hold_to_its_unfolding(inner, e, out, again.val, Some(ty));
            return Some(on);
            return true;
            return true;
            return ty;
            seen.push(on);
            self.ambient(first.cx).instances,
            self.as_first_read(cx, e)?
            self.ask_dropped_from(owed + usize::from(!closed))?;
            self.calls.len(),
            self.carried(goal.faces)
            self.conjunction(guard),
            self.found.len(),
            self.horizon(mark, Ends::TheText)?;
            self.idle.len(),
            self.items.writer.begin_with(self.m, it.ty);
            self.lifts.calls_that_wait.push((g, t, None));
            self.lifts.calls_that_wait.push((g, t, None));
            self.lifts.forms.again.len() as u32,
            self.lifts.forms.calls.push((e, cx, tm, ty));
            self.lifts.forms.found.push((cx, tm));
            self.lifts.forms.idle.push(e);
            self.lifts.forms_that_wait.push((g, [ty, tm]));
            self.lifts.read_in_a_type.push((t, self.now.ends));
            self.looks.refusal_for_a_form().filter(|_| line.is_some())
            self.m.body_text(d, antt_values::Held::NONE)?,
            self.m.meter.walk(1 + lams.len() as u64);
            self.m.meter.walk(1);
            self.m.meter.walk(1);
            self.m.meter.walk(1);
            self.m.meter.walk(1);
            self.m.meter.walk(1);
            self.m.type_text(d),
            self.m.within(1 << 16, data).unwrap_or(true)
            self.mk(Node::OutS(tm))
            self.numbers.len(),
            self.owe_term(inner, [tm, form.ty], at, false);
            self.read.len(),
            self.settle()?;
            self.taken.len(),
            self.tree[it.d].name.at,
            self.twice.len(),
            self.under_symbols(&outside, tm, true),
            self.under_symbols(&outside, ty, false),
            self.whole_name(it.d),
            serves,
            since,
            Some((
            Some((t, Text::Call(call))) => {
            Some(_) if !self.m.conv_ty(cx.depth() as usize, a, b) => self.gives_two_types(text),
            Some(_) if self.first_open(a).is_some() || self.first_open(b).is_some() => {
            Some(AtTheEnd::Refused(again, _)) => Some(again),
            Some(end) => self.ends_with_its_type(t, out, end),
            Some(it) => Err(self.is_unsaid(it)),
            Some(left) => left,
            Some(t)
            Some(t) => Err(NotYetSupported::UnfoldInReadMoreThanOnce.at(self.tree.at(t))),
            Some(t) => self.may_wait(cx, t, out),
            sort,
            Sort::Kan(l) => {
            symbol: None,
            syntax::Cof::And(a, b) | syntax::Cof::Or(a, b) => work.extend([a, b]),
            syntax::Cof::Eq(r, s) => all.extend([r, s].into_iter().filter_map(|it| match it {
            syntax::Cof::Forall(_, it) => work.push(it),
            syntax::Cof::Var(x) => all.push(x),
            tactic,
            tactic: Some(by),
            terms.extend((form.parameters.iter()).map(|&l| self.m.out().var(cx.index(l))));
            terms.push(self.block_parameter(cx, k, Place::default()).ok()?.0.tm);
            terms.push(var(self, l));
            text,
            text: e,
            Text::Call(call) => Some(Thing::Item(self.tree[call].tactic)),
            Text::Unfold(..) => !self.lifts.forms.idle.contains(&t),
            texts.extend(self.instances_by_name(cx));
            through: it.through.map(Thing::Item),
            through: None,
            tm
            tm = call(self, holder, inside.len());
            tm,
            todo.extend(&self.m.terms.children(t)[usize::from(stated)..]);
            todo.extend(self.m.body_text(e, open));
            todo.extend(self.m.bound_of(p).iter().filter(|&&q| met.insert(q)));
            todo.extend(self.m.terms.children(t));
            todo.extend(self.m.terms.children(t));
            todo.push(self.m.type_text(e));
            tree.walk(text, |t| {
            true => None,
            true => Ok(()),
            true => read(self),
            true => self.unread(|el| el.check(inner, body, inside)),
            true => self.with_computed_solutions(empty, t, false),
            ty = match self.m.node(ty) {
            ty = self.m.out().pi(x, proofs, ty);
            ty,
            ty: self.eval(inner, ty),
            types: false,
            unsaid: self.first_unsaid(since, true),
            use Text::{Back, Call, Global, Tuple, Var};
            Vec::from_iter((faces.into_iter()).map(|it| [it[0], it[1]].map(|v| self.quote(cx, v))));
            Vec::from_iter(self.assumed(cx).map(|it| it.clause)),
            Vec::new()
            Vec::new(),
            View::Rigid(d, ..) if self.m.is_sealed(d) => {
            want: false,
            while let Some(Named::Subject(case)) = named {
            while let Some(on) = beneath_plain_binders(tree, t) {
            {
            {
            {
            |c: &syntax::Clause| c.wheres.is_empty() && self.find_text(c.body, long).is_none();
            |el: &mut Self| !row.private && el.names_what_is_hidden(own, &mut Set::default());
            |it: &(_, TmId, _)| matches!(self.tree[it.1], Text::Unfold(..)) && self.is_open(it.0);
            |it: &(u32, Entry)| it.1 == Entry::Var && !self.recursion_around(cx).contains(&it.0);
            || (self.m.terms.children(t).iter()).any(|&c| self.names_what_is_hidden(c, seen))
            || self.lifts.forms.how_many() > 0
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } {
            })
            })
            })),
            }));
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
        !(self.tree.blocks.is_empty() || it.opaque || it.axiom || self.sketch)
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
        (!names.iter().any(hole)).then_some(())?;
        (!self.tree.blocks.is_empty()).then(|| self.uses_of(shared.len(), ty, body))
        (all, own): (&[Tm], &[Tm]),
        (all.into_iter()).try_for_each(|(cx, text, both)| self.calls_give_one_type(cx, text, both))
        (at, closed): (Place, bool),
        (from..self.lifts.unsaid.len()).find_map(|k| {
        (left.filter(|_| self.holes_met() == 0)).map_or(Ok(()), |it| self.gives_two_types(it.1))
        (psi, ty, tm, bounded): (Vec<SymId>, Tm, Tm, bool),
        (self.free_in(ty).into_iter().chain(self.free_in(body)))
        (self.is_direct(d) || matches!(tree[clauses], [it] if !self.names_a_member(it.body)))
        (self.lifts.forms.again).push((first, cx.depth() - first.cx.depth()));
        (self.lifts.forms.constants.iter()).any(|it| it.0 == head)
        (self.looks.is_declared_here(Ref(table, id))).then(|| (id, self.looks.row_of(it)))
        (self.m.terms.lams(body).0 >= shared).then_some(())?;
        (self.now.inside, self.now.branch) = outer;
        (self.taken.drain(taken..)).for_each(|k| self.numbers[k].1 = false);
        (shared > 0 && shared == row.block_params() && !row.axiom && written).then_some(())?;
        ))
        );
        );
        );
        );
        );
        );
        *left = match left.checked_sub(terms.app(t).map_or(1, |it| it.1.len())) {
        *self.lifts.forms.strict.get_or_insert_with(|| {
        .at(at)
        .at(self.tree.at(t))
        // (a `where` function counts as its text)
        // (a call takes what its term names; where others read it, or the form is data, when that is computed)
        // (a constant is named by the first of a block)
        // (a look-up takes what its term names; one in another context may have taken any candidate)
        // (a reading that went into no term bounds none)
        // (a signature is read before the group is known to be a sketch)
        // (a type that stays shut is for the check of the text)
        // (another branch may have been read meanwhile, for what waited)
        // (the faces of the goal are entered as they are written)
        // (the kernel has seen what is computed here)
        // (what waits by choice in a form's text speaks before the form)
        // (with how many binders lie around, and the levels of the λs)
        // (with no hole in reach and no call to be refused the kernel checks it as it is lifted, also in a sketch)
        [cx, inner]: [Cx; 2],
        ])
        _ => None,
        _ => return None,
        a_copy: bool,
        again: Val,
        all
        all
        all.any(|it| self.find_text(e, |t| t == it.1).is_some())
        all.into_iter().any(|it| self.hangs_on_a_hole(it)) || self.is_left_to_a_hole(on)
        all.iter().any(open)
        all: &[Tm],
        antt_values::data::any_node(self.m.terms, t, &mut Set::default(), is)
        at.map_or(Vec::new(), |k| self.lifts.forms.unfolded[k].clone())
        body: Option<Tm>,
        body: TmId,
        body: TmId,
        both.unwrap_or_else(|| self.mk(Node::Top))
        c.stands_in(inner);
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        d: DeclId,
        d: DeclId,
        e: TmId,
        e: TmId,
        e: TmId,
        e: TmId,
        else {
        else {
        else {
        Err(found.at(self.tree[d].name.at))
        faces.extend(self.met_in_other_branches(cx, e, base)?);
        First {
        for &(constant, text) in &self.lifts.forms.constants {
        for &(e, _) in opened {
        for &p in &face {
        for &syntax::Named { item: g, at } in &self.tree[names] {
        for (_, there, tm, ty) in calls {
        for (_, was, tm) in Vec::from_iter(self.lifts.forms.read.iter().copied().filter(stands)) {
        for (e, row) in unfolded {
        for (g, t, end) in Vec::from_iter(ended) {
        for k in (0..n).rev() {
        for k in 0..self.lifts.forms.found.len() * usize::from(chosen) {
        for k in 0..shared as usize {
        for l in Vec::from_iter(faces.chain(taken).chain(found)) {
        for on in open {
        for t in names {
        for x in vars {
        form: &mut Form,
        forms.numbers[k].1 = true;
        forms.taken.push(k);
        FormsMark([
        found
        goal: Goal,
        goal: Val,
        guard: &[SymId],
        guard: &[SymId],
        held: Held,
        idle.find(|&l| {
        if !(for_others || needs.is_empty()) {
        if !forms.numbers.iter().any(free) {
        if !forms.numbers.iter().any(|it| it.0 == e) {
        if !guard.is_empty() {
        if !guard.is_empty() {
        if !needs.is_empty() {
        if !psi.is_empty() {
        if !seen.insert(t) {
        if !self.m.terms.children(tm).is_empty() || self.m.terms.var(tm).is_some_and(of_a_let) {
        if !self.m.terms.hole(it.ty) {
        if !self.tree[d].sealing.opaque {
        if (a_type || known.forms == 0) && !needs.is_empty() {
        if all && these.iter().all(speaks) && these.iter().any(form) {
        if any {
        if carried + self.met_in_other_branches(cx, e, base)?.len() > faces.len() {
        if covers.is_empty() {
        if form(self, on).is_none() && !matches!(on, On::Blank(b) if call(self, b)) {
        if let (Node::Def(d, _), None | Some(true)) = (self.m.node(t), private) {
        if let (Some(t), Some(open)) = (self.makes_a_term(first.text), first.open) {
        if let (Text::Call(_), Some(View::Blank(g, _))) =
        if let Some((first, _)) = taken {
        if let Some((k, mut listed, added)) =
        if let Some((out, ty)) = self.as_first_read(cx, e)? {
        if let Some(it) = first.unsaid {
        if let Some(known) = self.lifts.forms.strict {
        if let Some(l) = self.idle_argument(cx, &form, &c) {
        if let Some(used) = used.filter(|it| it.contains(&false) && self.has_lifted_nothing()) {
        if let Some(View::Blank(g, _)) = out.val.some().map(|v| self.m.view(v))
        if let Some(View::Blank(g, _)) = out.val.some().map(|v| self.m.view(v)) {
        if met.as_mut().is_some_and(|it| !it.insert(t)) {
        if more.is_empty() {
        if psi.is_empty() {
        if psi.is_empty() {
        if self.ambient(cx).header != 0 || matches!(root, DeclKind::Open { defines: false, .. }) {
        if self.infers_by_value(cx) && self.group_holds(crate::text::UNFOLD) {
        if self.infers_by_value(cx) && self.group_holds(crate::text::UNFOLD) {
        if self.lifts.end_with_their_type.len() <= from {
        if self.lifts.end_with_their_type.len() > from {
        if self.names_a_helper(tm) {
        if self.now.ends != 0 && self.now.in_a_type {
        if self.sketch {
        if self.tree[d].private || self.looks.is_built() {
        if self.value_with_strict_fields() != Some(e) {
        it: &Stated,
        it: &Stated,
        k as u32 + 1
        known: &mut Known,
        let ((pis, ty), (_, body)) = (self.beneath(ty, n), self.beneath(body, n));
        let (_, by, at, again) = self.lifts.unsaid[k];
        let (again, instances) = (
        let (around, all) = (self.ambient(cx).case, &mut self.lifts.forms.cases);
        let (at, inner) = (self.tree.at(e), self.unfolding(cx, &psi));
        let (bound, at) = (self.conjunction(guard), self.tree[members[0]].name.at);
        let (cx, unfolded) = (self.face(cx, s), self.lifts.forms.unfolded.len() as u32);
        let (DeclKind::Function { ty: stated, .. }, true) =
        let (face, id) = (self.m.held_of(face), self.m.outer_id(e.0).1);
        let (face, mut needs) = (self.m.face_of(e), Vec::new());
        let (first, late) = (self.eval(cx, out.tm), Late::Says(Rc::new(no)));
        let (forms, mut all) = (&mut self.lifts.forms, vec![e]);
        let (from, depth) = (lifts.end_with_their_type.len(), lifts.unended.len());
        let (inner, at) = (self.unfolding(cx, &form.psi), self.tree.at(form.text));
        let (mark, lifts) = (self.mark(), &mut self.lifts);
        let (mut all, here) = (
        let (mut all, mut seen) = (vec![on], Vec::new());
        let (mut all, mut seen) = (Vec::new(), Set::default());
        let (mut found, mut seen) = (Vec::new(), Set::default());
        let (mut needs, mut met) = (Vec::new(), Set::default());
        let (mut terms, mut shared) = (vec![c.terms[0]], 0);
        let (mut texts, mut found, mut any) = (vec![form.text], Vec::new(), false);
        let (mut todo, mut all, mut met) = (line.to_vec(), Vec::new(), Set::default());
        let (mut todo, mut seen) = (Vec::from_iter(self.m.body_text(form, face)), Set::default());
        let (mut todo, mut seen, mut unfolded) = (all.to_vec(), Set::default(), Vec::new());
        let (mut ty, mut body) = (it.ty, body);
        let (n, own) = (shared as usize, self.beneath(body, shared as usize).1);
        let (out, sort) = read?;
        let (outside, inside, star) = (self.symbols(cx), self.symbols(inner), self.mk(Node::Star));
        let (plain, goal) = (self.without_helpers(tm), self.eval(cx, form.ty));
        let (prefix, names) = (&self.looks.around().prefix, names.join(","));
        let (symbols, for_others) = line.map_or((&[][..], false), |it| (it.0, it.1));
        let (table, id) = match it {
        let (tree, it) = (self.tree, self.tree[d]);
        let (tree, mut names, mut helpers) = (self.tree, Vec::new(), Set::default());
        let (tree, mut todo) = (self.tree, Vec::from_iter(value));
        let (tree, root) = (self.tree, &self.tree[self.tree.root()]);
        let (ty, base) = (self.quote(cx, goal.ty), self.m.open(goal.ty));
        let (ty, body) = (
        let (ty, mut tm) = (self.pi_over(&c, c.terms[0]), c.terms[1]);
        let (ty, tm) = (
        let (whole, at) = (self.whole_name(it.d), self.tree[it.d].name.at);
        let (whole, at, psi) = (
        let (wire, f) = self.put_own(Role::Declared, &whole, it.ty, Body::Defined(body), at)?;
        let a_form = u32::from(row.is_none() && !face.is_empty());
        let a_type = !known.types && row.is_some() && self.gives_types(e);
        let again = match self.at_the_end(cx, true) {
        let all = params.map(|it| it.vars.len() as u32).sum();
        let all = self.lifts.calls_that_wait.iter_mut();
        let all = self.m.greatest_of(&[&self.symbols(cx), more].concat());
        let all = std::mem::take(&mut self.lifts.forms.twice);
        let all = Vec::from_iter(all.iter().map(|&p| self.mk(Node::Sym(p))));
        let all = Vec::from_iter(named.into_iter().map(|it| it.1));
        let around = &self.looks.around().blocks;
        let at = (self.ambient(cx).unfolded as usize).checked_sub(1);
        let at = self.tree.at(e);
        let bars = |t| matches!(self.tree[t], Text::Hole { .. } | Text::Call(_));
        let body = body.map_or(Body::Late, Body::Defined);
        let both = all.into_iter().reduce(|a, b| self.mk(Node::And(a, b)));
        let c = match self.closing(inner, &[], &[form.ty, form.tm], false) {
        let call = self.calls_a_tactic(t);
        let call = self.find_text(e, |t| self.calls_a_tactic(t) && !read(t));
        let call = self.find_text(text, |t| self.calls_a_tactic(t));
        let call = self.find_text(text, |t| self.calls_a_tactic(t));
        let call = |el: &mut Self, f, stars: usize| {
        let call = |el: &Self, b| el.lifts.calls_that_wait.iter().any(|it| it.0 == b);
        let call = |t: &&TmId| chosen && matches!(tree[**t], Text::Call(_));
        let calls = Vec::from_iter(self.lifts.forms.calls.iter().filter(here).copied());
        let carried = faces.len();
        let case = *all.entry((around, covers)).or_insert(next);
        let causes = open.iter().map(|&on| self.cause_of(on));
        let constant = self.put_own(Role::Form, &whole, ty, Body::Sealed, at)?.1;
        let cx = self.mark_cx(cx, antt_tree::finding::Mark::Form);
        let cx = self.with_ambient(cx, |it| it.in_a_form |= !psi.is_empty());
        let d = self.m.def_id(wire);
        let declares = |it| matches!(it, DeclKind::Data { .. } | DeclKind::Record { .. });
        let DeclKind::Function { clauses, .. } = it.kind else {
        let empty = self.empty_cx();
        let ended = self.lifts.end_with_their_type.extract_if(from.., ends);
        let ends = |it: &mut (_, _, AtTheEnd)| all || soon(it.2);
        let face = self.m.face_of(form);
        let face = symbol.map_or(psi, |p| self.mk(Node::Sym(p)));
        let face = Vec::from_iter(self.m.greatest(face));
        let faces = faces.filter(|&l| matches!(self.m.entry_at(cx.k, l), Entry::Dim | Entry::Cof));
        let faces = if self.is_subtype(base) || self.partial(base).is_some() {
        let faces = self.free_in(goal).into_iter().map(|x| cx.depth() - 1 - x);
        let fields = self.fields_that_are_constants(body);
        let find = |el: &Self, b| el.lifts.calls_that_wait.iter().position(|it| it.0 == b);
        let form =
        let form = Form {
        let form = |el: &Self, on| {
        let form = |t| form(t) && !self.lifts.forms.idle.contains(&t);
        let form = |t| matches!(self.tree[t], Text::Unfold(..)) && !read(t);
        let form = |t| matches!(self.tree[t], Text::Unfold(..));
        let FormsMark([numbers, taken, read, idle, calls, found, twice]) = mark;
        let found = found?;
        let found = read(self);
        let found = Scope::HiddenInWhatIsShown {
        let found = ty.and_then(|ty| {
        let free = |it: &(TmId, bool)| *it == (e, false);
        let from = (self.lifts.unsaid.iter().rposition(older)).map_or(0, |k| k + 1);
        let goal = self.m.zonk(cx.k, form.ty);
        let goes_on = self.lifts.unended.contains(&self.now.ends);
        let gone = |t| matches!(self.m.node(t), Node::Blank(b) if self.role(b) == Blanks::Dropped);
        let head = self.m.principal_of(v);
        let head = self.m.terms.head_of(t);
        let held = self.m.held_of(all.clone());
        let here = self.ambient(cx);
        let here = self.ambient(cx);
        let here = self.ambient(cx);
        let here = |it: &&(TmId, Cx, Tm, Val)| written.contains(&it.0);
        let hides =
        let hole = |&t: &TmId| matches!(tree[t], Text::Hole { .. }) && self.was_met(t);
        let inner = self.in_a_form(cx, &psi);
        let inner = self.outside_the_clause(inner);
        let inside = Goal {
        let is = |node: Node| matches!(node, Node::Con(c, _) | Node::PathCon(c, _) if c == it);
        let it = item_named(self.m, t)?;
        let it = self.m.con_id(it.data, it.con);
        let it = self.tree[d].sealing;
        let its =
        let k = forms.numbers.iter().position(free).expect("a number");
        let Kernel::Con(it) = it else {
        let Kernel::Def(wire) = row.kernel else {
        let kinds = (0..).zip(self.m.entries_at(cx.k, 0..cx.depth()));
        let lacks = Vec::from_iter(noted.copied().filter(|&l| !c.keeps(l)));
        let later = Vec::from_iter(these.extract_if(from.., |it| !all && speaks(it)));
        let leaves = self.leaves || self.nothing_open() && self.find_text(body, bars).is_none();
        let left = self.lifts.forms.twice.first();
        let levels = Vec::from_iter(kinds.filter(its).map(|it| it.0));
        let lift = move |el: &mut El, when| {
        let listed = self.looks.refusal_for_a_form().map(|it| it.1);
        let long = |t| matches!(tree[t], Text::Let { .. } | Text::Elim { .. });
        let makes = |t| match self.tree[t] {
        let most = most.ok()?;
        let most = self.closing_with(cx, &[], &terms, (false, true), &|_| false, &[]);
        let mut all = self.lifts.forms.constants[since..].iter();
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut c = match c {
        let mut faces =
        let mut holder = self
        let mut idle = c.levels().into_iter().filter(|&l| !most.keeps(l));
        let mut inner = self.in_a_form(cx, &psi);
        let mut known = Known {
        let mut named = Vec::from_iter(all.iter().map(|p| (name(p), *p)));
        let mut named = Vec::new();
        let mut needs = self.needs_to_show(all, &opened, Held::NONE, &mut known);
        let mut open = Vec::new();
        let mut open = Vec::new();
        let mut psi = self.guard(names)?;
        let mut todo = Vec::from_iter(all.iter().map(|&t| (t, 0, Vec::new(), false)));
        let mut ty = self.m.type_text(e);
        let mut used = vec![false; n];
        let mut vars = Vec::new();
        let name = self.looks.name_of(Ref(Table::Def, self.m.outer_id(d.0).1));
        let name = |p: &SymId| self.looks.name_of(Ref(Table::Def, self.m.outer_id(p.0).1));
        let names = Vec::from_iter(members.iter().map(|&d| self.own_name(d)));
        let names = |it| {
        let next = all.len() as u32 + 1;
        let no = move |_: &mut El, _| {
        let noted = (self.ambient(cx).parameters as usize).checked_sub(1);
        let noted = noted.iter().flat_map(|&k| &self.lifts.forms.parameters[k]);
        let number = self.lifts.forms.parameters.len() as u32;
        let number = self.number_of_form(form.text);
        let of_a_let = |x| self.m.entry_at(cx.k, cx.depth() - 1 - x) == antt_values::Entry::Let;
        let older = |it: &(On, _, _, _)| self.born_before(since, it.0);
        let on_a_side = call && self.first_branch(cx).is_some();
        let open = causes.min_by_key(|&on| (self.hangs_on_a_hole(on), self.rank_in_words(on)));
        let open = crate::told::meta(open);
        let open = move |el: &mut El| match el.nothing_open() {
        let open = |g: &Item| !self.looks.row(*g).private && self.looks.row(*g).unfoldable;
        let opened = self.opened_for_others(if for_others { symbols } else { &[] });
        let out = move |it: &(First, u32)| row(self.ambient(it.0.cx).again);
        let out = self.wait(cx, goal, at, until, Speaks::RefusesLast, lift)?;
        let outer = (self.now.inside, self.now.branch.take());
        let outer = std::mem::replace(&mut self.leaves, leaves);
        let outer = std::mem::replace(&mut self.now.ends, lifts.begun);
        let owed = listed.is_some_and(|all| all.iter().all(|&g| self.others_unfold(&[g])))
        let owed = self.owed_so_far();
        let own = self.lifts.forms.cases.len() as u32;
        let params = tree[tree.blocks].iter().flat_map(|b| &tree[b.params]);
        let parts = self.mk(Node::Sys(faces));
        let plain = match terms.node(t) {
        let plain = matches!(self.tree[here.decl].kind, DeclKind::Function { .. });
        let private = row.map(|g| self.looks.row(g).private);
        let psi = self.conjunction(&form.psi);
        let psi = self.opened_by(cx, e, names)?;
        let psi = self.opened_by(cx, e, names)?;
        let read = calls.is_empty() || !self.is_in_a_shut_body(cx) || {
        let read = match leaves {
        let read = self.ty(inner, body, taken.is_some());
        let read = |t| self.lifts.read_in_a_type.contains(&(t, self.now.ends));
        let root = self.tree[self.tree.root()].kind;
        let row =
        let row = item_named(self.m, t).and_then(|it| self.looks.row_of(it));
        let row = self.looks.row(g);
        let s = self.m.holding(held);
        let serves =
        let serves = self.serves_the_group(cx, text, serves);
        let shared = find(self, b).map(|k| self.lifts.calls_that_wait[k]);
        let shared = row.shared_with(&self.looks.around().blocks)?.1;
        let short =
        let short = self.is_shorthand(own, &mut { SHORTHAND }, Some(&mut Set::default()));
        let Some((_, t, Some(since))) = shared else {
        let Some(beta) = faces
        let Some(e) =
        let Some(first) = first else {
        let Some(it) = needs.first() else {
        let Some(since) = self.first_branch(cx) else {
        let Some(View::Blank(g, _)) = out.val.some().map(|v| self.m.view(v)) else {
        let soon = |it| matches!(it, AtTheEnd::Refused(_, true));
        let speaks = |it: &(_, _, AtTheEnd)| matches!(it.2, AtTheEnd::Speaks);
        let stands = |it: &(_, _, Tm)| it.0 == e && !gone(it.2);
        let tactic = match self.tree[t] {
        let taken = if psi.is_empty() {
        let taken = self.candidate_levels(cx).take_while(|_| any);
        let taken = taken.filter(|&l| c.keeps(l) || self.m.entry_at(cx.k, l) == Entry::Let);
        let takes = |el: &Self, g| el.looks.row(g).shared_with(around).unwrap_or_default().1;
        let terms = self.m.terms;
        let texts = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
        let theirs = |el: &mut Self| {
        let these = &mut self.lifts.end_with_their_type;
        let these = &self.lifts.end_with_their_type[from..];
        let these = all.filter(|it| it.0.0 >= first.since.blanks);
        let tm = call(self, constant, outside.len());
        let tm = read?.tm;
        let tm = self.lam_over(&c, tm);
        let tm = self.with_computed_solutions(inner, form.tm, true);
        let tree = self.tree;
        let ty = self.bounded_by(ty, &faces);
        let ty = self.computed_reading(cx.k, goal, Val::NONE);
        let ty = self.mk(Node::Sub(it.ty, face, holder));
        let ty = self.mk(Node::Sub(ty, psi, tm));
        let until = Until::Asked(Box::new(open));
        let used =
        let value = self
        let var = |el: &mut Self, l| el.m.out().var(cx.index(l));
        let whole = format!("{prefix}{}", Made::Symbol(&names));
        let whole = Made::Form(number).below(&self.decls.first);
        let written = row.kind == Kind::Def && Made::Generated.above(&row.name).is_none();
        let written = Set::from_iter(names.iter().filter(call));
        lifts.begun += 1;
        lifts.unended.push(lifts.begun);
        line: Option<(&[SymId], bool, Tm)>,
        loop {
        Made::Abbrev.above(name).is_some()
        match (self.m.body_text(e, face), row) {
        match call.and_then(|_| self.find_text(text, form)) {
        match call.map(|t| (t, self.tree[t])) {
        match call.or_else(|| self.find_text(e, form)) {
        match goes_on && self.now.in_a_type && !a_copy {
        match self.at_the_end(cx, on_a_side || call && self.now.in_a_type) {
        match self.find_text(text, |t| self.calls_a_tactic(t)) {
        match self.first_unsaid(since, false) {
        match self.lifts.for_a_twin && self.m.first_in_term(t).is_none() {
        match self.lifts.unended.contains(&self.now.ends) {
        match self.looks.row(g).kernel {
        match self.m.view(head) {
        match sort {
        match tree[it] {
        members: &[DeclId],
        mut body: Tm,
        mut todo: Vec<Tm>,
        named.dedup();
        named.into_iter().any(|g| match self.looks.row(g).kernel {
        named.sort_by(|p, q| segments(p.0).cmp(segments(q.0)));
        names: List<syntax::Named>,
        names: List<syntax::Named>,
        Need {
        needs
        needs
        Node::Con(c, _) | Node::PathCon(c, _) => {
        Node::Data(d, sort, _) => Kernel::Sort(Sort {
        Node::Def(d, _) => Kernel::Def(m.outer_id(d.0).1),
        Node::Record(r, _) => Kernel::Record(m.outer_id(r.0).1),
        None
        NotYetSupported::ReadAgainWhileOpen {
        NotYetSupported::ReadAgainWhileOpen {
        Ok((
        Ok(())
        Ok(())
        Ok((Kernel::Def(wire), f))
        Ok(all)
        Ok(found)
        Ok(out)
        Ok(out)
        Ok(Out::term(if form.bounded {
        Ok(psi)
        Ok(self.m.greatest_of(&all))
        Ok(self.with_ambient(cx, |it| (it.again, it.instances) = (again, instances)))
        open = Vec::from_iter(
        open.retain(|&on| !self.born_before(since, on));
        open: Held,
        opened: &[(DefId, Item)],
        opened: &[(DefId, Item)],
        out: Out,
        plain
        private == Some(true)
        psi.retain(|&p| !self.m.symbol_holds(cx.k.held(), p));
        read: impl FnOnce(&mut Self) -> Res<T>,
        reason = "face_of has read the seal, and greatest_of reads the bounds"
        reason = "face_of has read the seal, and held_of the bounds"
        reason = "face_of has read the seal, and held_of the bounds"
        self.all_open(out.tm, &mut open);
        self.ambient(cx).in_a_form && self.group_holds(crate::text::UNFOLD)
        self.ask_dropped_from(owed)?;
        self.became_at_a_leaf(cx, e, out.tm, goal);
        self.beyond(cx, form, c, false)?;
        self.beyond(cx, form, c, true)
        self.calls.truncate(calls);
        self.constants.len()
        self.find_text(text, makes)
        self.form_is_read(cx, e, (psi, ty, tm, !faces.is_empty()), goal.ty)
        self.found.truncate(found);
        self.idle.truncate(idle);
        self.in_a_case(cx, vec![own])
        self.is_shorthand(t, &mut { SHORTHAND }, None)
        self.leaves = outer;
        self.lifts
        self.lifts.end_with_their_type.extend(later);
        self.lifts.end_with_their_type.push((g, t, end));
        self.lifts.for_a_form = false;
        self.lifts.for_a_form = false;
        self.lifts.for_a_form = false;
        self.lifts.for_a_form = true;
        self.lifts.for_a_form = true;
        self.lifts.for_a_form = true;
        self.lifts.forms.constants.len()
        self.lifts.forms.constants.push((constant, form.text));
        self.lifts.forms.numbers.is_empty()
        self.lifts.forms.parameters.push(levels);
        self.lifts.forms.read.push((e, cx, out.tm));
        self.lifts.forms.unfolded.push(all);
        self.lifts.unended.truncate(depth);
        self.lifts.unsaid.push((on, by, at, again));
        self.m.deeper();
        self.m.deeper();
        self.m.meter.probe();
        self.may_wait(cx, t, out)
        self.mk(Node::Sub(ty, beta, parts))
        self.now.ends = outer;
        self.now.inside |= taken.is_none();
        self.numbers.truncate(numbers);
        self.put_symbol(&whole, bound, at).map(Some)
        self.read.truncate(read);
        self.same(Site::new(cx, at, late), ty, [first, again], false, no)?;
        self.settle()?;
        self.still_unsaid(mark).map(|()| found)
        self.these_end(from, true)?;
        self.twice.truncate(twice);
        self.unfolding(cx, psi)
        self.until_these_end(true, read)
        self.was_read(cx, e, out)?;
        self.with_ambient(cx, |it| it.case = case)
        self.with_ambient(cx, |it| it.parameters = number)
        self.with_ambient(cx, |it| it.unfolded = unfolded)
        Some((0..n).filter(|&k| used[k]).collect())
        Some(match () {
        std::iter::successors(row(self.ambient(cx).again), out)
        symbol: Option<SymId>,
        symbols.iter().rev().fold(t, |t, &p| {
        terms.extend(form.parameters.iter().map(|&l| var(self, l)));
        terms.into_iter().for_each(|t| self.all_open(t, &mut all));
        terms.iter().for_each(|&t| self.all_open(t, &mut open));
        Text::Lam(all, body) => tree[all].iter().all(plain).then_some(body),
        Text::Let { pat, body, .. } => takes_nothing_apart(tree, pat).then_some(body),
        these.for_each(|it| it.2 = it.2.or(Some(first.since)));
        ty: Option<Val>,
        unfolded.extend(opened.iter().map(|&(e, g)| (e, Some(g))));
        use Node::*;
        used
        used: Option<&[bool]>,
        Vec::new()
        while let Some((t, depth, mut lams, field)) = todo.pop() {
        while let Some(on) = all.pop() {
        while let Some(p) = todo.pop() {
        while let Some(t) = todo.pop() {
        while let Some(t) = todo.pop() {
        while let Some(t) = todo.pop() {
        while let Some(t) = todo.pop() {
        while let Some(text) = texts.pop() {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }))
        }),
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
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[expect(
    #[expect(
    #[expect(
    #[expect(clippy::disallowed_methods, reason = "face_of has read the seal")]
    #[expect(clippy::disallowed_methods, reason = "held_of has read the bounds")]
    #[expect(clippy::disallowed_methods, reason = "held_of has read the bounds")]
    #[expect(clippy::disallowed_methods, reason = "the set was made by held_of")]
    ) -> Res {
    ) -> Res<(Kernel, Tm)> {
    ) -> Res<(Kernel, Tm)> {
    ) -> Res<(Out, Sort)> {
    ) -> Res<Option<SymId>> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Result<Closing, Unclosed>> {
    ) -> Res<T> {
    ) -> Vec<Need> {
    ) -> Vec<Tm> {
    )]
    )]
    )]
    /// [`El::value_with_strict_fields`], once it has been asked
    /// `calls_give_one_type` of the pairs that were open when it was asked.
    /// `chosen`: what look-ups and calls have taken counts too.
    /// `copies`: also in a term that is read more than once.
    /// `t`: the call or form.
    /// A body that says no more than its name does.
    /// A closed term of a group that may have a twin, with its solutions computed.
    /// A definition that unfolds everywhere, with its twin if it has one (s4 §4.12). `used`: none, if it can have none.
    /// a form that stands without this lacks none.
    /// A text that names share has been read in `cx` since the mark, to these terms. They serve all names if they leave nothing of their
    /// After so many, one that stands in the text.
    /// all that were put, withdrawn or not, each with its text
    /// also at a binder inside a `let`, form or check
    /// An `unfold … in` stands around, or one has been lifted.
    /// As far as the marks tell: a statement does not turn on its body.
    /// As far as the text tells.
    /// Beside an `unfold … in` two readings of a type differ in no call's term.
    /// by number: the form, and whether it has been read
    /// each reading of a form, with its context and what it became
    /// Each reading of the text could be told another.
    /// has been bound since is in the contexts of blanks alone.
    /// How many forms the walk is in. Outside them nothing can meet a need, so the walk stops at the first.
    /// In a type's place.
    /// is read under these symbols; whether other modules can assume them by naming `d`; and its type. `own`: the types of its private fields or siblings.
    /// it serves the later names
    /// Its place in the list, and what is open in it; unless `all` count, where the text is known to be read again.
    /// Itself; of a form that waits, what is open or unread in it that was made since the mark; of a call, what it waits for.
    /// names of a module above, the scope pass holds.)
    /// no variable beyond those. One that does was spelled into what was inferred.
    /// Notes at that value which variables lie around it.
    /// nothing hidden, and the signature has no form, which a print could not tell from those.
    /// Of a definition that is shown by its body: first what opens it, then what the body needs.
    /// Of a group that is admitted, no such readings are left.
    /// Of an `abbrev` of the blocks around that has no twin, though it is short enough as a graph: the parameters that it uses.
    /// own open but forms that wait for what is older, or if the text makes a term and holes alone are open.
    /// readings follow.
    /// Reads a type with nothing around it, or a text that is read more than once.
    /// Refuses if other modules see, in these terms of `d`, a value that they can neither write nor unfold (s3 §3.1). `line`: the terms are of its body, which
    /// solutions, its type and the types and values of those entries name when they are computed.
    /// terms, or in a `data` or `record` declaration or the parameters of a block, nothing after that type decides it.
    /// texts that are read once more, each with how many variables have come in since
    /// that this is assumed; none: no place will do
    /// The blank or level stands for what a constructor or section, at `at`, does not say of its type.
    /// The call or form `t` has become `out`. If it waits in a type that is read more than once, whose readings may come to different
    /// the calls in forms and in `where` functions beside them, with their terms and types
    /// The constant of the first reading equals, where it unfolds, what the second reading has made of the text.
    /// The constant's arguments (s4 §4.15): what the term names as it is written, with `where` functions written out, and what its
    /// the constant's type and what it stands for, in the form's context
    /// The context with these symbols assumed.
    /// the definition in whose body it stands
    /// The definition or type that the node names, and its row, if this module declares it. (Another module has been held to the rule itself. What a text
    /// The definitions that are fields: beneath λs, `let`s and record values alone, at the variables of those λs.
    /// The file's `pub` definitions that unfold under a line, but for those that are held to the rule themselves.
    /// The first reading serves the next name: the calls that wait in it are made for all.
    /// The forms of a text are numbered as they are written when the first is read, less those known by then to open nothing; later
    /// the forms that open nothing
    /// The holder of the body, and the constant (s4 §4.14). Returns what stands for the function where it unfolds.
    /// the levels of the variables around it: lists that contexts name
    /// the levels of variables that the constant takes though it does not need them
    /// the numbers that were given, in order
    /// The readings in earlier branches of the faces around, each on the face where it meets this one (s4 §4.15).
    /// The record value or tuple that the body is, beneath λs and `let`s that take nothing apart, if its fields may hold forms only by having one element at most.
    /// The same of a case: what is read once waits as long as the type around it is read.
    /// The same of one that has been read.
    /// The sealed definition on which a head form is stuck.
    /// The shared texts around that are read once more, the innermost first, one for each name before, with how far out that began.
    /// The symbol of an abstract function or block.
    /// The symbols that are assumed here.
    /// the symbols that are assumed, in the order of assumption: lists that contexts name
    /// The symbols that the form adds to those that hold.
    /// The symbols under which the named definitions unfold (s4 §4.14).
    /// The terms hold a hole, or what is open in them is left to one.
    /// The text beneath is in no term, so its readings have nothing to agree on.
    /// The text beneath is the copy of its clause for these constructors, each with its whole place.
    /// The text in hand waits: so do the calls and forms in it.
    /// The type at which the constant is made: a subtype, if it has faces.
    /// the type is a subtype of the form's
    /// The types to which these lead and that no rule holds: those of private definitions and of private fields, and the parts of private types.
    /// The variables around that value which `c` lacks, if the form is written as one of its fields and has one element at most. Every way to a field passes them, so
    /// two readings of a type, in which something is open
    /// Unless `all` do, only those that end inside a `let`, form or check too.
    /// What `b` stood for is `out`. A call that names share leaves nothing of its own open but calls that wait, which are held alike.
    /// what a copy of a clause covers, within the copy around it
    /// what each definition needs beyond that
    /// What is inferred is made of the goal and of the types and values of what the text names or a look-up may take, so the constant takes
    /// what it has left open, as a refusal names it
    /// what look-ups have found there
    /// what the declaration's own line assumes
    /// What these terms and the bodies of `opened` need beyond `held`, each once.
    /// Where a text is read whose first reading does not serve: one that makes a term is refused, since two readings may make two. What
    /// Whether a form names an `unfoldable pub` definition whose unfolding opens the symbol: in its term, or in its list if the text is at hand.
    /// Whether it is a type or a family of types, as far as its type shows through abbreviations.
    /// Whether no one has to open a form in the body of `d` that opens more than the line: each is a field whose type has one element at most and shows
    /// Whether other modules may unfold one of these, which one symbol seals.
    /// whether private types count too
    /// Whether the term names something private that has no body to show.
    /// Whether the text holds a tactic's call. One beside a form is refused, since it cannot be read again.
    /// Which of the blocks' parameters a closed definition uses.
    again: Vec<(First, u32)>,
    BlankOrigin, CannotInfer, DependsOnUnadmitted, ExpectedType, Matter, NotYetSupported, Scope,
    bounded: bool,
    by_a_form: bool,
    calls: Vec<(TmId, Cx, Tm, Val)>,
    cases: Map<(u32, Vec<u32>), u32>,
    constants: Vec<(Tm, TmId)>,
    fn at_the_end(&self, cx: Cx, copies: bool) -> Option<AtTheEnd> {
    fn beside_a_hole(&mut self, on: On, terms: [Tm; 2]) -> bool {
    fn beyond(&mut self, cx: Cx, form: &Form, c: &Closing, chosen: bool) -> Option<u32> {
    fn bounded_by(&mut self, ty: Tm, faces: &[[Tm; 2]]) -> Tm {
    fn ends_with_its_type(&mut self, t: TmId, out: Out, end: AtTheEnd) -> Res {
    fn fields_that_are_constants(&mut self, all: &[Tm]) -> Vec<DefId> {
    fn first_unsaid(&mut self, since: Mark, all: bool) -> Option<(usize, On)> {
    fn form_is_read(
    fn forms_are_strict_fields(&mut self, d: DeclId, body: &[Tm], known: &mut Known) -> bool {
    fn gives_two_types(&self, text: TmId) -> Res {
    fn gives_types(&mut self, e: DefId) -> bool {
    fn hold_to_its_unfolding(
    fn holds_the_constructor(&mut self, t: Tm, it: Kernel) -> bool {
    fn idle_argument(&mut self, cx: Cx, form: &Form, c: &Closing) -> Option<u32> {
    fn in_a_form(&mut self, cx: Cx, psi: &[SymId]) -> Cx {
    fn is_shorthand(&mut self, t: Tm, left: &mut usize, mut met: Option<&mut Set<Tm>>) -> bool {
    fn is_twin(&self, d: DefId) -> bool {
    fn is_unsaid(&self, (k, open): (usize, On)) -> Finding {
    fn left_open_by(&mut self, on: On, since: Mark) -> Option<On> {
    fn lift_form(&mut self, cx: Cx, mut form: Form, goal: Val) -> Res<Out> {
    fn makes_a_term(&self, text: TmId) -> Option<TmId> {
    fn met_in_other_branches(&mut self, cx: Cx, e: TmId, ty: Val) -> Res<Vec<[Tm; 2]>> {
    fn named_here(&mut self, t: Tm) -> Option<(u32, Option<Item>)> {
    fn names_what_is_hidden(&mut self, t: Tm, seen: &mut Set<Tm>) -> bool {
    fn names_what_opens(&mut self, form: DefId, p: SymId) -> bool {
    fn needs_to_show(
    fn needs_to_unfold(&mut self, e: DefId, row: Option<Item>, known: &mut Known) -> Vec<Need> {
    fn never(hidden: Item) -> Need {
    fn number_of_form(&mut self, e: TmId) -> u32 {
    fn opened_by(&mut self, cx: Cx, e: TmId, names: List<syntax::Named>) -> Res<Vec<SymId>> {
    fn opened_for_others(&mut self, line: &[SymId]) -> Vec<(DefId, Item)> {
    fn opens_under(&mut self, g: Item, open: Held) -> bool {
    fn others_unfold(&self, all: &[Item]) -> bool {
    fn parameters_of_a_field(&mut self, cx: Cx, form: &Form, c: &Closing) -> Vec<u32> {
    fn support(
    fn types_not_held(
    fn under_symbols(&mut self, symbols: &[SymId], t: Tm, lam: bool) -> Tm {
    fn until_these_end<T>(&mut self, all: bool, read: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
    fn used_by_a_shorthand(&mut self, g: Item) -> Option<Vec<usize>> {
    fn uses_of(&mut self, n: usize, ty: Tm, body: Tm) -> Vec<bool> {
    fn value_with_strict_fields(&mut self) -> Option<TmId> {
    forms: u32,
    found: Vec<(Cx, Tm)>,
    hidden: Item,
    idle: Vec<TmId>,
    in_a_block: bool,
    let mut work = vec![cof];
    let plain = |it: &syntax::LamBinder| !matches!(it, syntax::LamBinder::Pattern(..));
    match tree[t] {
    matches!(tree[p], syntax::Pat::Var(_) | syntax::Pat::Blank)
    needs: Map<DefId, Vec<Need>>,
    numbers: Vec<(TmId, bool)>,
    open: Held,
    open: Option<On>,
    parameters: Vec<u32>,
    parameters: Vec<Vec<u32>>,
    psi: Vec<SymId>,
    pub cx: Cx,
    pub fn all_readings_are_compared(&self) -> Res {
    pub fn at_a_value(&mut self, cx: Cx, e: TmId) -> Cx {
    pub fn back_to(&mut self, mark: FormsMark) {
    pub fn body_may_be_short(&self, d: DeclId) -> bool {
    pub fn calls_gave_one_type(&mut self) -> Res {
    pub fn calls_give_one_type(&mut self, cx: Cx, text: TmId, [a, b]: [Val; 2]) -> Res {
    pub fn check_unfold(
    pub fn computed_for_a_twin(&mut self, t: Tm) -> Tm {
    pub fn conjunction(&mut self, all: &[SymId]) -> Tm {
    pub fn copies(&self, cx: Cx, since: u32) -> impl Iterator<Item = (TmId, u32)> {
    pub fn first_reading(&mut self, text: TmId, cx: Cx, terms: &[Tm], since: Mark) -> First {
    pub fn forms_lifted(&self) -> usize {
    pub fn guard(&mut self, names: List<syntax::Named>) -> Res<Vec<SymId>> {
    pub fn has_calls_alone(&self, text: TmId) -> Res<bool> {
    pub fn has_lifted_a_form(&self, since: usize, e: TmId) -> bool {
    pub fn how_many(&self) -> usize {
    pub fn in_a_case(&mut self, cx: Cx, covers: Vec<u32>) -> Cx {
    pub fn in_no_case(&mut self, cx: Cx) -> Cx {
    pub fn is_a_forms_call(&self, t: Tm) -> bool {
    pub fn is_beside_a_form(&self, cx: Cx) -> bool {
    pub fn is_short(&mut self, t: Tm) -> bool {
    pub fn left_unsaid(&mut self, cx: Cx, on: On, (by, at): (Thing, Place)) {
    pub fn mark(&self) -> FormsMark {
    pub fn may_have_a_twin(&self, d: DeclId) -> bool {
    pub fn may_wait(&mut self, cx: Cx, t: TmId, out: Out) -> Res {
    pub fn no_form_is_read(&self) -> bool {
    pub fn note_a_call(&mut self, cx: Cx, e: TmId, tm: Tm, ty: Val) {
    pub fn note_a_look_up(&mut self, cx: Cx, tm: Tm) {
    pub fn once_more(&mut self, cx: Cx, first: Option<First>) -> Res<Cx> {
    pub fn own_symbol(
    pub fn put_plain(
    pub fn put_sealed(
    pub fn read_again_while_open(&self, t: TmId, open: On, again: ReadAgain) -> Finding {
    pub fn serves_another(&mut self, first: First) {
    pub fn shows_nothing_hidden(
    pub fn still_serves(&mut self, b: BlankId, out: Out) -> Res {
    pub fn still_unsaid(&mut self, since: Mark) -> Res {
    pub fn symbols(&self, cx: Cx) -> Vec<SymId> {
    pub fn these_end(&mut self, from: usize, all: bool) -> Res {
    pub fn unfold_type(
    pub fn unfolding(&mut self, cx: Cx, more: &[SymId]) -> Cx {
    pub fn until_it_ends<T>(&mut self, read: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
    pub fn until_the_case_ends<T>(
    pub fn uses(&mut self, shared: &Shared, ty: Tm, body: Tm) -> Option<Vec<bool>> {
    pub fn waits_on(&mut self, v: Val) -> Vec<Item> {
    pub fn waits_unread(&mut self, cx: Cx, out: Out) -> Res {
    pub fn was_read(&mut self, cx: Cx, t: TmId, out: Out) -> Res {
    pub serves: bool,
    read: Vec<(TmId, Cx, Tm)>,
    Refused(ReadAgain, bool),
    since: Mark,
    Some(match m.node(t) {
    Speaks,
    strict: Option<Option<TmId>>,
    symbol: Option<SymId>,
    taken: Vec<usize>,
    text: TmId,
    text: TmId,
    Thing,
    through: Option<Item>,
    tm: Tm,
    twice: Vec<(Cx, TmId, [Val; 2])>,
    ty: Tm,
    types: bool,
    unfolded: Vec<Vec<SymId>>,
    unsaid: Option<(usize, On)>,
    use antt_tree::ids::{Con, Sort};
    while let Some(it) = work.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Seals, `unfolding` lines, twins and `unfold … in` (s4 §4.12, §4.14, §4.15).
/// A form that has been read and is to be lifted.
/// A twin's body has no more nodes, as a tree.
/// The body of a λ or a `let` that binds names alone.
/// The first reading of a text that several names share.
/// The item that the node names.
/// What a term needs of a place where other modules see it, and what they would meet without it.
/// What becomes of a term that still waits when the type around it has been read.
const SHORTHAND: usize = 256;
fn beneath_plain_binders(tree: &syntax::Tree, t: TmId) -> Option<TmId> {
fn takes_nothing_apart(tree: &syntax::Tree, p: syntax::PatId) -> bool {
fn variables_of(tree: &syntax::Tree, cof: syntax::CofId, all: &mut Vec<syntax::Var>) {
impl El<'_, '_> {
impl Forms {
impl Need {
pub enum AtTheEnd {
pub fn item_named(m: &mut antt_values::Machine, t: Tm) -> Option<Kernel> {
pub struct First {
pub struct Forms {
pub struct FormsMark([usize; 7]);
struct Form {
struct Known {
struct Need {
use antt_tree::finding::parts::ReadAgain;
use antt_tree::finding::{
use antt_tree::ids::{Ref, Table};
use antt_tree::made::{About, NoteKind, Role};
use antt_tree::names::{Made, segments};
use antt_tree::rows::{Kernel, Kind};
use antt_tree::syntax::{self, ArgPat, DeclId, DeclKind, List, Tm as Text, TmId};
use antt_tree::{Finding, Item, Place};
use antt_values::conv::Reads;
use antt_values::globals::Field;
use antt_values::hash::{Map, Set};
use antt_values::{Binder, BlankId, DefId, Entry, Held, Name, Node, SymId, Tm, Val, View};
use crate::block::Shared;
use crate::decl::{Stated, binder_sort};
use crate::items::{Body, Question};
use crate::lift::{Closing, Unclosed};
use crate::wait::{Ending, Ends, Late, Mark, On, Role as Blanks, Site, Speaks, Until, When};
use crate::{Cx, El, Goal, Named, Out, Res, Sort};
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
};
