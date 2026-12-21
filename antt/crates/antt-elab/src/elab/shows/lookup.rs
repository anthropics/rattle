



















































                            return Outline::Unknown;
                            |it| matches!(it, View::IType | View::CofType | View::PrfType(_));
                        if binder(view_unless_defined(st, dom)) {
                        let binder =
                        let family = self.outline(st, (family, depth), how).a_type();
                        let family = st.dims(it, &Vec::from_iter(far));
                        let far = (0..st.m.binds(it) as u32).map(|k| Val::dim(FAR + how.left + k));
                        let rest = self.outline(st, (rest, depth), how);
                        let rest = st.inst(cod, x);
                        let x = st.m.var((FAR + how.left) as usize, dom);
                        return Outline::Former(Former::Path, vec![family]);
                        return Outline::Function(Box::new(rest.a_type()));
                        self.outline(st, (all[all.len() - 1 - (i - bound) as usize], depth), how)
                        self.outline_under(st, all[(i - bound) as usize], *outside, how)
                        }
                    && (kept.1.iter()).all(|it| its.is_apart_from_the_end_of(&it.1))
                    (args.len() as u32, Around::Values(&args, depth)),
                    (self.outline_under(st, family, (around, bound), how)).a_type()
                    _ => return Outline::Unknown,
                    around.push(None);
                    Around::Terms(all, outside) => {
                    Around::Values(all, depth) => {
                    beneath(family, &around);
                    beneath(rest, &around);
                    body.into_iter().for_each(|it| beneath(it, &given));
                    continue;
                    continue;
                    continue;
                    continue;
                    d,
                    how,
                    let body = self.body_beneath(d, given.len() as u32);
                    let bound = bound + dimensions.len() as u32;
                    st,
                    todo.extend(around.into_iter().nth_back(i as usize).flatten());
                    View::Data { sort, app } => (Former::Data(sort), app.args),
                    View::Ext(it) => {
                    View::Pi { dom, cod, .. } => {
                    View::Record { id, app } => (Former::Record(id), app.args),
                    View::SubTy([beneath, ..]) => return self.outline(st, (beneath, depth), how),
                    || (self.module_prefix_of(&self.seen.row(*g))).is_some_and(|it| it.1 > first)
                    }
                    }
                    }
                    }
                && it.in_the_signature == self.signature_state.is_none()
                )
                .and_then(|(shown, ..)| ShownTerm::try_of(&shown).map(Box::new)),
                .filter(|(_, not_in_scope, _)| not_in_scope.is_empty())
                .filter(|row| row.private || Made::Generated.above(row.name).is_some()),
                .then_some(Referent::Variable(all[k].0 as usize))
                _ => break,
                _ => continue,
                _ => None,
                beneath(ts.field(fields, k).1, &within);
                binder: self.named_implicit(&it.binder),
                f != g || xs.iter().zip(ys).any(|(x, y)| x.is_apart_from(y))
                first = first.or(inside);
                given.insert(0, Some((x, scope)));
                head = f;
                head: self.named_bare(&it.head, None),
                id.is_inserted() || instances.is_some_and(|it| it.binders.contains(id))
                it.lifted.spine.entries().iter().any(later)
                its.is_alone_among(&variables, None) && !barred.iter().any(|it| it.0 == *d)
                its.is_alone_among(&variables, Some(k))
                K::App(f, _) => (t, arguments) = (f, arguments + 1),
                K::DataTy(..) | K::Type(_) => return true,
                K::Def(d, _) => {
                K::ExtBody(family, _) => {
                K::InS(it) | K::OutS(it) => t = it,
                K::Pi(_, _, rest) | K::Ext(_, rest) => {
                K::RecordTy(id, _) => (self.record_read(id).expect("admitted").fields, given),
                K::RecTy(fields) => (fields, around),
                K::Var(Ix(i)) if given.is_empty() => {
                KernelRef::Def(d) if row.axiom => Some((d, row.name.as_str())),
                KernelRef::Sealed(d) => Some((d, row.name.as_str())),
                let (d, args) = (st.def(d), args.to_vec());
                let (former, args) = match view(st, w.v) {
                let [one, other] = sides.map(|t| ts.children_under(t));
                let argument = |x| self.outline(st, (x, depth), how);
                let family = ts.ext_parts(head).map(|(dimensions, family, _)| {
                let given = (arguments.len() as u32, Around::Terms(&arguments, &outside));
                let later = |at: &SpineAt| matches!(at, SpineAt::Var(l) if *l >= first);
                let of_blocks = row.telescope.iter().take(row.module.parameters() as usize);
                let outside = (around, bound);
                let parts = (one.into_iter().zip(other)).map(|(a, b)| ([a.0, b.0], depth + a.1));
                let parts = parts.filter(|it| seen.insert((*it, inside.is_some())));
                let rest = self.outline_under(st, rest, (around, bound + 1), how);
                let row = self.seen.row(*g);
                let shared = self.parameters_passed(&row, passes);
                of_blocks.skip(shared as usize).all(Option::is_some)
                Outline::Former(former, args.into_iter().map(argument).collect())
                Outline::Stuck(Rigid::Variable(Lvl(l)), true)
                passes.gives_terms()
                return false;
                return match around {
                return Outline::Former(Former::Path, family.into_iter().collect());
                return Outline::Function(Box::new(rest.a_type()));
                return refusal;
                return self.outline_of_a_call(st, d, given, how);
                scopes.push(within.to_vec());
                self.0.set(false);
                self.outline_of_a_call(
                todo.extend(parts.map(|(sides, depth)| (sides, depth, inside)));
                todo.push((t, scopes.len() - 1));
                ty = if w.glued { break } else { beneath };
                within.push(None);
                x != y && (*a_type || *another)
                }
                }
                }
                }
                });
                };
                };
            && self.ast.instances().is_some_and(|it| it.public)
            (asked.map_or_else(apart, |it| it.contains(&all[k])))
            (Outline::Former(f, xs), Outline::Former(g, ys)) => {
            (Outline::Function(_), Outline::Function(_)) => false,
            (Outline::Stuck(x, a_type), Outline::Stuck(y, another)) => {
            (Outline::Unknown, _) | (_, Outline::Unknown) => false,
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
            (self.look_ups.in_scope.borrow().as_ref()).filter(|it| it.0 == key)
            (super::Held, std::rc::Rc<super::Display>),
            (t, lambdas) = (body, lambdas + 1);
            (ty, cx.k.quote(st, ty))
            (usize, usize, u32, ([bool; 3], u64)),
            (variables, found)
            *alone &= !(marked.iter()).any(|it| it.0 == *its && self.has_values_apart(it.1));
            .1
            .all(|(k, other)| Some(k) == own || self.is_apart_from_the_end_of(other))
            .chain(kept.1.iter().filter_map(definition));
            .collect()
            .collect()
            .collect();
            .filter(|(id, _)| {
            .filter(|_| asked.is_none());
            .filter(|it| it.0 == key && it.2.lists_as(self.seen));
            .filter(|l| l.0 < cx.lvl().0 && !cx.leaves_behind(*l))
            .filter_map(|(_, slot)| Some(slot?.0))
            .filter_map(|it| it.2)
            .filter_map(|row| match row.kernel {
            .iter()
            .left_out
            .map(Referent::Def)
            .map(|((d, its), name)| (d, its, ty(name)))
            .set(Some((key, held, self.seen, found.clone())));
            .take()
            // (a `pattern abbrev` may stand for a constructor with such a field)
            // (η can make two values with different heads equal, but no two types)
            _ => (false, trees.term(t)),
            _ => None,
            _ => None,
            _ => return None,
            _ => return Outline::Unknown,
            _ => self.is_apart_from(other),
            _ => true,
            _ => unreachable!("the session writes these two"),
            _ => unreachable!("the session writes these two"),
            _ => {
            _ if w.v.neutral() => Outline::Unknown,
            alone,
            arguments.push(x);
            at,
            binder,
            binder,
            by,
            d.filter(|_| outlines[k].is_alone_among(&outlines, Some(k)))
            d.filter(|d| {
            fn drop(&mut self) {
            for k in 0..fields.len() {
            for_a_host: cx.display.guest.is_some(),
            forced: forced_to.is_some(),
            forced_to: (forced_to.map(|it| self.shown_val(cx, st, &it, false)))
            Form::Call(d, _, args) => {
            Form::Var(l) if l < depth && st.m.part(w.v, 0).as_universe().is_some() => {
            found.map(|it| (Vec::new(), it)).chain(calls).collect(),
            found.retain(|it| !matches!(it.1, Referent::Variable(l) if matched(l)));
            head = f;
            head,
            head: Box::new(head),
            how,
            if alike {
            in_the_signature,
            it.at.start <= refusal.span.start
            K::DataTy(sort, _) => Former::Data(sort),
            K::Def(d, _) => Applied::Definition(d),
            K::Def(d, _) => {
            K::Ext(..) => {
            K::Lam(_, body) => Some(body),
            K::Pi(_, a, rest) if !matches!(ts.get(a), K::IType | K::CofType | K::PrfType(_)) => {
            K::Pi(_, domain, _) => (true, trees.term(domain)),
            K::RecordTy(id, _) => Former::Record(id),
            K::SubTy(beneath, ..) => return self.outline_under(st, beneath, (around, bound), how),
            K::Var(Ix(i)) => Applied::Variable(Lvl(depth + lambdas - 1 - i)),
            K::Var(Ix(i)) if i >= bound && arguments.is_empty() => {
            kept.0 = scope;
            kept.1 = self.outlines_of(st, &self.names_in_scope());
            LeftOut,
            let (fields, mut within) = match ts.get(head) {
            let (inside, alike) = (inside.or(filled.iter().find(found)), go_alike(ts, sides));
            let (mut variables, mut found) = self.left_out_here(cx, st);
            let added = crate::matter::Added::AnInstanceWasLookedUp {
            let apart = || {
            let by = sides.map(|t| Applied::of(ts, t, depth));
            let found = |it: &&&Filled| by.iter().any(|by| by.as_ref() == Some(&it.by));
            let matched = |l: usize| cx.display.matched.has(Lvl(l as u32));
            let mut around = scopes[scope].clone();
            let mut beneath = |t: TmId, within: &[Option<(TmId, usize)>]| {
            let mut given = Vec::new();
            let mut ty = cx.k.lookup(st, depth - 1 - l.0).expect("in scope").ty;
            let Some((mut head, scope)) = todo.pop() else {
            let t = cx.k.quote(st, ty);
            level: is_a_level(cx, st, goal),
            match ts.get(t) {
            matches!(self.ast.get(*it), Tm::Head(Head::Where(_))) && self.is_in_scope(*it)
            None => (*l, times[&as_written[k]] == 1),
            None => (None, Outline::Unknown),
            None => Outline::Unknown,
            None => Some(&instances.here),
            other => other,
            Outline::Former(Former::Record(_) | Former::Data(_), _)
            Outline::Function(codomain) => self.is_apart_from_the_end_of(codomain),
            Outline::Stuck(head, _) => Outline::Stuck(head, true),
            place.0,
            return (alone, Vec::new());
            return (alone, Vec::new());
            return false;
            return false;
            return false;
            return names.clone();
            return None;
            return None;
            return None;
            return None;
            return Outline::Unknown;
            return Outline::Unknown;
            return refusal;
            return show(self, st);
            return Vec::new();
            self,
            self.ast.tree(),
            self.head_name(*name);
            self.look_ups.in_scope.replace(Some((key, names.clone())));
            self.metas.zonk_to_show(ts, st, t)
            self.signature_state.is_some(),
            Some((d, ty, levels)) => ((levels == 0).then_some(d), self.outline_of_closed(st, ty)),
            Some((k, _)) => instances.above_blocks.get(k),
            Some(found) => (*l, found.contains(l)),
            Some(it) => self.outline_under(st, it, (arguments, 0), how),
            st.step();
            std::rc::Rc::as_ptr(&cx.display).addr(),
            super::seen::Seen<'a>,
            Tm::Head(Head::Global(g, _)) => Some(self.seen.row(*g))
            Tm::Head(Head::Global(g, passes)) => {
            Tm::Head(Head::Global(g, passes)) => {
            Tm::Head(Head::Where(it)) => self.where_fns.get(*it).is_some(),
            Tm::Head(Head::Where(it)) => self.where_fns.get(*it).is_some_and(|it| {
            ty = beneath;
            ups.for_an_entry.get(),
            ups.found_again.is_some(),
            variables.retain(|it| !matched(it.0.0 as usize));
            wanted: ShownTerm::of(&wanted),
            while let (w, Form::Sub(beneath, ..)) = (st.force(ty), st.m.view(st.peek(ty))) {
            while let K::App(f, x) = ts.get(head) {
            why: Box::new(why),
            |it| it.read.clone(),
            || !self.patterns.is_empty()
            || (self.ast.instances()).is_some_and(|it| !it.binders.is_empty())
            || (self.instances_here()).is_some_and(|it| !it.names.is_empty())
            || crate::incr::instances_read(self.block_in_hand.map(|it| it.1), std::iter::empty()),
            || in_blocks && self.names_in_scope().into_iter().any(takes_one)
            || self.instances_that_count(cx).iter().any(matched)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if inside.is_some() {
            } else {
            })
            })
            })
            }),
            };
            };
            };
            };
            };
        && k.conv_at(st, ty, a?, x)
        && k.conv_at(st, ty, b?, y))
        && k.conv_tp(st, ty, at)
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self,
        (
        (!passes.gives_terms()).then_some(())?;
        (0..given).try_fold(self.seen.def_body_read(d)?.term()?, beneath)
        (a, b) = (f, g);
        (around, bound): (Around<'_>, u32),
        (as_written.iter()).for_each(|it| *times.entry(*it).or_default() += 1);
        (binder, head): (NamedItem, NamedItem),
        (definitions.into_iter().zip(outlines).zip(names))
        (found, at): (TmId, Span),
        (given, arguments): (u32, Around<'_>),
        (goal, forced_to): (Val, Option<Val>),
        (head, binder): (String, ImplicitBinder),
        (names.filter_map(private))
        (printed.iter_mut()).for_each(|it| it.told_computed = !a_function);
        (self.look_ups.unnamed.borrow_mut()).extend(unnamed.iter().cloned());
        (self.look_ups.unnamed.borrow_mut()).extend(unnamed.iter().cloned());
        (self.signature_state.is_none() || unfolds)
        (ty, depth): (Val, u32),
        (unnamed.iter_mut()).for_each(|it| it.instance = instances.contains(&Lvl(it.level)));
        (why, asked): (NotFilled, Vec<super::error::Related>),
        )
        )
        ) && (all.iter().enumerate())
        );
        )>,
        // (a blank in the signature is not decided by the body)
        // (each term has the number of its scope: what its variables stand for, the innermost last, where that is an argument)
        // (one that comes to be admitted may fit)
        // (what `IsSet A` or `Discrete A` unfolds to tells nothing)
        // (what stands behind a face has a value only where the face holds)
        ];
        _ => (level_of(&k, st, rest).filter(|it| it.1 == 1)?.0, 2),
        at: Span,
        bound.push((x, dom));
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        d: DefId,
        false
        for ((_, alone), its) in alone.iter_mut().zip(&as_written) {
        for _ in 0..PARTS_READ {
        for name in here.iter().flat_map(|it| &it.not_admitted) {
        found
        how.left -= 1;
        how.left -= 1;
        how: &mut Reading,
        how: &mut Reading,
        how: &mut Reading,
        if !(all.iter()).any(|it| matches!(self.ast.get(*it), Tm::Head(Head::Where(_)))) {
        if !self.is_seen_outside() {
        if (cx.display.guest.as_ref()).is_some_and(|it| it.instances_aside) {
        if filled.is_empty() {
        if how.left == 0 {
        if how.left == 0 {
        if kept.0 != scope {
        if let Some((_, names)) =
        if let Some(it) = first {
        if let View::IType | View::CofType | View::PrfType(_) = view_unless_defined(st, dom) {
        if matches!(view_unless_defined(st, dom), View::PrfType(_)) {
        if self.look_ups.for_an_entry.get() || all.is_empty() && names.is_empty() {
        impl Drop for Ends<'_> {
        k = k.bind(st, name, dom);
        k = k.bind(st, name, dom);
        let (definitions, outlines): (Vec<_>, Vec<_>) = names.iter().map(outlined).unzip();
        let (KernelRef::Def(d) | KernelRef::Sealed(d)) = self.seen.kernel_of(*g) else {
        let (mut lambdas, mut arguments) = (0, 0u32);
        let (mut todo, mut first) = (vec![(types.map(graph), cx.lvl().0, None)], None);
        let (mut todo, mut scopes) = (vec![(ty, 0)], vec![Vec::new()]);
        let (numbered, named) = (&super::unify::ByNumber, &crate::fillings::tree::unrenamed);
        let (place, ups) = (cx.identity(), &self.look_ups);
        let (shown, unnamed, _) = self.shown_val(cx, st, &v, false);
        let (ts, depth) = (self.terms(), cx.lvl().0);
        let (ts, mut head, mut arguments) = (self.terms(), ty, Vec::new());
        let (ts, mut seen) = (self.terms(), crate::hash::Set::new());
        let (wanted, unnamed, mut printed) = self.shown_val(cx, st, &goal, true);
        let _ends = Ends(&self.look_ups.for_an_entry);
        let a_function = matches!(view(st, goal), View::Pi { .. });
        let all = self.instances_here().map_or(&[][..], |it| &it.names);
        let all = self.instances_that_count(cx);
        let alone = |(k, d): (usize, Option<DefId>)| {
        let alone = |(k, l): (usize, &Lvl)| match asked {
        let anew = || {
        let argument = |x: &TmId| self.outline_under(st, *x, (around, bound), how);
        let around = (Around::Values(&[], 0), 0);
        let as_written = Vec::from_iter(types.iter().map(|it| written(it.1)));
        let asked = told.map(|it| &it.1);
        let barred = self.barred_instances();
        let before = |it: &&Filled| {
        let beneath = |body, _| match self.terms().get(body) {
        let bound = names.iter().copied().filter(bound).collect();
        let bound = |it: &TmRef| {
        let by = Applied::of(self.terms(), found, cx.lvl().0);
        let calls = told.into_iter().flat_map(|it| it.2.iter().cloned());
        let declared = self.seen.def_read(d)?;
        let definition = |(d, its, _): &(Option<DefId>, Outline, _)| {
        let definitions: Vec<_> = definitions.into_iter().enumerate().map(alone).collect();
        let end = st.m.run_of(&[end]);
        let filled = by.map(|by| Filled {
        let filled: Vec<&Filled> = self.look_ups.filled.iter().rev().filter(before).collect();
        let finding = Finding::InstanceIsNotFilled {
        let former = match ts.get(head) {
        let found = (variables.iter().enumerate().filter_map(variable))
        let found = known.map_or_else(anew, |it| it.3);
        let graph = |ty| {
        let head = match ts.get(t) {
        let held = (place.1, cx.display.clone());
        let here = self.instances_here();
        let how = (how, super::solutions(self));
        let how = [
        let in_blocks = !self.modules.blocks.is_empty() || !self.where_names.is_empty();
        let in_the_signature = self.signature_state.is_none();
        let instances = self.ast.instances();
        let instances = self.ast.instances()?;
        let instances = self.instance_variables(cx);
        let key = (
        let key = (self.ast.tree(), self.block_in_hand.map(|it| it.0));
        let known = ups
        let left = PARTS_READ;
        let marked = kept
        let marked = Vec::from_iter(marked.map(|it| (written(it), it)));
        let matched = |l: &Lvl| l.0 > first && cx.display.matched.has(*l);
        let mut alone: Vec<(Lvl, bool)> = all.iter().enumerate().map(alone).collect();
        let mut kept = self.look_ups.outlined.borrow_mut();
        let mut levels = self.instance_binders(cx);
        let mut levels = self.instance_binders(cx);
        let mut levels = self.instance_variables_hidden_or_not(cx);
        let mut levels: Vec<Lvl> = (cx.surface.innermost_first_by_id().into_iter())
        let mut refusal = ElabError::of(at, finding).with_related(asked);
        let mut times: crate::hash::Map<_, u32> = Default::default();
        let mut trees = crate::fillings::tree::Walk::over(ts, numbered, named);
        let mut ty = declared.ty;
        let mut unnamed = self.look_ups.unnamed.borrow().clone();
        let mut written = |t| match ts.get(t) {
        let names = self.instances_here().into_iter().flat_map(|it| &it.names);
        let names = self.instances_here().map_or(&[][..], |it| &it.names);
        let names: Vec<_> = (all.iter().copied().filter(|it| self.is_in_scope(*it))).collect();
        let outlined = |it: &(Val, _)| self.outline(st, (it.0, depth), &mut Reading::new());
        let outlined = |name: &TmRef| match self.declaration_of(*name) {
        let private = |name: &TmRef| match self.ast.get(*name) {
        let scope = Some((self.ast.tree(), self.block_in_hand.map(|it| it.0), bound));
        let shown = show(self, st);
        let Some((found, calls)) = self.look_ups.found_here.take() else {
        let Some(first) = cx.k.first_of_the_cube() else {
        let takes_one = |name: TmRef| match self.ast.get(name) {
        let Tm::Head(Head::Global(g, passes)) = self.ast.get(name) else {
        let told = (self.look_ups.found_again.as_ref()).filter(|it| it.0 == cx.identity().0);
        let ts = self.terms();
        let ty = |name: &TmRef| Some(self.declaration_of(*name).filter(|it| it.2 == 0)?.1);
        let typed = |l: &Lvl| {
        let types = Vec::from_iter(all.iter().map(typed));
        let unfolds = self.of_an_abbrev || self.of_an_unfoldable;
        let variable = |(k, its): (usize, &Outline)| {
        let variables: Vec<Outline> = types.iter().map(outlined).collect();
        let View::Pi { name, dom, cod } = view(st, rest) else {
        let View::Pi { name, dom, cod } = view(st, ty) else {
        let w = st.force(ty);
        let x = k.value(st, 0);
        let x = k.value(st, 0);
        levels
        levels
        levels
        levels
        levels.dedup();
        levels.retain(|l| !cx.display.hidden.has(*l) || cx.display.matched.has(*l));
        levels.retain(|l| !cx.display.hidden.has(*l));
        levels.retain(|l| !cx.display.matched.has(*l));
        levels.sort_by_key(|l| std::cmp::Reverse(l.0));
        loop {
        match (self, other) {
        match other {
        match self {
        match self.ast.get(name) {
        match self.block_in_hand {
        match self.body_beneath(d, given) {
        match st.m.view(w.v) {
        matches!(
        mut refusal: ElabError,
        names
        names: &[TmRef],
        Option<(
        Option<(u32, Option<usize>, Vec<TmRef>)>,
        Outline::Former(former, arguments.iter().rev().map(argument).collect())
        Reading { left }
        refusal
        refusal
        rest = st.inst(cod, x);
        return None;
        return None;
        self.compute_long_terms_later(cx, st, printed.as_slice(), &refusal);
        self.has_met_an_instance_binder()
        self.instances_here().map_or_else(
        self.look_ups.a_binder_was_inserted
        self.look_ups.filled.extend(filled);
        self.look_ups.for_an_entry.set(true);
        self.look_ups.found_again = None;
        self.look_ups.found_again = Some((cx.identity().0, found, calls));
        self.outline_under(st, ty, around, &mut Reading::new())
        self.reads_the_instances();
        self.say_what_a_form_waits_for(cx, &mut refusal);
        self.say_what_the_text_cannot_name(cx, &unnamed, &mut refusal);
        self.seen.instances_are_read(self.what_a_look_up_reads());
        show()
        show: impl FnOnce(&mut Self, &mut Reader<'_, '_>) -> T,
        shown
        ShownTerm::of(&shown)
        Some((d, ty, declared.level_params))
        Some((head, arguments.checked_sub(lambdas)?))
        st.m.on_a_face(path, end)
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        struct Ends<'a>(&'a std::cell::Cell<bool>);
        ty = st.inst(cod, x);
        ty: TmId,
        types: [Val; 2],
        unnamed.retain(|it| it.level < cx.lvl().0);
        ups.left_out
        variables.iter().any(|it| it.0.0 > first)
        Vec<(Option<DefId>, Outline, Option<TmId>)>,
        View::Ext(_) => (rest, 1),
        while let K::App(f, x) = ts.get(head) {
        while let K::Lam(_, body) = ts.get(t) {
        while let K::SubTy(beneath, ..) = self.terms().get(ty) {
        while let Some((sides, depth, inside)) = todo.pop() {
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
    #[allow(clippy::type_complexity)]
    #[allow(clippy::type_complexity)]
    #[allow(clippy::type_complexity)]
    #[cold]
    (k.conv_tp(st, ty, again)
    (st.m.binds(path) == 1).then_some(())?;
    ) -> ElabError {
    ) -> ElabError {
    ) -> Outline {
    ) -> Outline {
    ) -> Outline {
    ) -> T {
    ) -> Vec<(Option<DefId>, Outline, Option<TmId>)> {
    ) {
    )>,
    .then_some((ty, level))
    /// [`Self::instance_variables`] with the subjects of the `elim`s around, which a look-up tries and does not take.
    /// `found`, a term of `cx`, was put for the omitted `binder` of `head`.
    /// `refusal`, of two `types` that differ. If they differ only in instances, as they are written, one of which was looked up before that place, it gets the advice to leave that argument to the types.
    /// `show` prints what may be an entry of a tactic's list. At an entry's end a `⦃x⦄` that is left out is not looked up, so it writes what it can.
    /// `show`, which prints the goal of a hole in `cx`. It leaves out just those instance variables and parents that the look-up finds again there.
    /// a `⦃x⦄` that the text does not write is bound somewhere
    /// a function type, by its codomain. One that may be over a dimension or a face is `Unknown`.
    /// a text that is read in several cases was refused in one
    /// alone, applied, projected or eliminated; and whether the whole is seen to be a type
    /// definition, where η does not make the two equal; and a candidate is in the second list if no other may end in its type. At a hole that list has the calls of parents too. It is empty in a host's term that is not read under its instances.
    /// for the goal that is being shown: its place, the variables that the look-up finds again there, and the calls of parents that it finds again
    /// how many more parts
    /// It stands where a type does.
    /// Of a value whose variables lie below `depth`.
    /// Of each of `names`, the outline of its type; its definition, if that has no level parameter and is alone among the others; and its type, if it has no level parameter.
    /// parameter in that block.
    /// The body of `d` beneath its first `given` λs.
    /// The definition that `name` names, its type beneath its seal and cubical subtypes, and how many level parameters it has. `None` of a name that passes terms, whose type is another.
    /// The instance variables, each with whether a print leaves it out if no text can name it; and the candidates that the look-up is known to find again. At a hole the look-up has told both of
    /// the last answer of [`Elab::left_out_of_prints`], behind its key, what keeps the key's addresses, and where its reads are listed
    /// the last answer of [`Elab::outlines_of`], with its key: the arena, the block in hand and the `where`-bound names in scope
    /// the names in scope, with their key: the arena and the block in hand
    /// The outline of `ty`, a term under `bound` binders.
    /// The outline of a call of `d` with `given` arguments, from the body of `d`.
    /// The private instances that do not unfold everywhere, if other modules read the text in hand: the signature of what is `pub`, or the body of such an `abbrev` or `unfoldable` definition.
    /// the same of the hole whose goal is shown next, as the core has told it
    /// the terms that a message prints next are types, to be read back for their instances
    /// The variables among the candidates.
    /// the variables that a refusal shows and the text cannot name
    /// the variables. Else a variable is left out unless the type of another is written alike (of two function types, the first domains are compared), or, outside a tactic's entry, that of a marked
    /// True if the two differ. False says nothing.
    /// values, whose own variables lie below that level
    /// What `t`, a term under `depth` variables, applies, through `in_s` and `out_s`, and to how many arguments. Each λ in front takes one off.
    /// Whether `name`, one of [`InScope::names`], is a candidate here: a `where`-bound function is in its clause, and a definition of a `module _` block with an explicit
    /// Whether a `⦃ ⦄` binder has been met or a marked definition is in scope.
    /// Whether a candidate of the type `other`, at any arguments, has another type than this one.
    /// Whether the closed type `ty` is seen to have values that η does not make equal: through records, functions, paths and definitions it comes to a data type or a universe.
    /// Whether the type of a candidate may name a dimension or a cofibration of `cx`, so that the look-up may find another under a face. `variables`: the instance variables.
    /// Whether this is a record or data type that none of `all` ends in, but for the one at the place `own`.
    /// with its arguments; a path type with its family; a tuple type with its fields
    >,
    at: Span,
    binder: ImplicitBinder,
    by: (Applied, u32),
    Data(SortRef),
    Definition(DefId),
    filled: Vec<Filled>,
    fn a_type(self) -> Outline {
    fn body_beneath(&self, d: DefId, given: u32) -> Option<TmId> {
    fn declaration_of(&self, name: TmRef) -> Option<(DefId, TmId, u32)> {
    fn has_values_apart(&self, ty: TmId) -> bool {
    fn instance_binders(&self, cx: &Cx) -> Vec<Lvl> {
    fn is_alone_among(&self, all: &[Outline], own: Option<usize>) -> bool {
    fn is_apart_from(&self, other: &Outline) -> bool {
    fn is_apart_from_the_end_of(&self, other: &Outline) -> bool {
    fn left_out_here(&self, cx: &Cx, st: &mut Reader<'_, '_>) -> LeftOut {
    fn new() -> Self {
    fn of(ts: &Terms, mut t: TmId, depth: u32) -> Option<(Applied, u32)> {
    fn outline(
    fn outline_of_a_call(
    fn outline_of_closed(&self, st: &mut Reader<'_, '_>, ty: TmId) -> Outline {
    fn outline_under(
    fn outlines_of(
    fn reads_the_instances(&self) {
    for _ in 0..2 {
    for_an_entry: std::cell::Cell<bool>,
    Former(Former, Vec<Outline>),
    found_again: Option<(usize, Vec<Lvl>, Vec<Found>)>,
    Function(Box<Outline>),
    head: String,
    in_scope: std::cell::RefCell<Option<((u32, Option<usize>), Vec<TmRef>)>>,
    in_the_signature: bool,
    left: u32,
    left_out: std::cell::Cell<
    let (mut k, mut rest, mut bound) = (k.clone(), goal, Vec::new());
    let (path, level) = match view(st, rest) {
    let [(x, ty), (y, again)] = bound[..] else {
    let [a, b] = [Val::ZERO, Val::ONE].map(|end| {
    let at = st.dims(path, &[Val::dim(k.lvl().0)]);
    let mut k = cx.k.clone();
    let View::Ext(path) = view(st, path) else {
    outlined: std::cell::RefCell<(
    Path,
    pub(super) a_binder_was_inserted: bool,
    pub(super) all_were_read: std::cell::Cell<bool>,
    pub(super) fn as_an_entry<T>(&self, show: impl FnOnce() -> T) -> T {
    pub(super) fn barred_instances(&self) -> Vec<(DefId, &'a str)> {
    pub(super) fn faces_bear_on_instances(&self, cx: &Cx, variables: &[(Lvl, bool)]) -> bool {
    pub(super) fn has_met_an_instance(&self) -> bool {
    pub(super) fn has_met_an_instance_binder(&self) -> bool {
    pub(super) fn instance_is_not_filled(
    pub(super) fn instance_variables(&self, cx: &Cx) -> Vec<Lvl> {
    pub(super) fn instance_variables_hidden_or_not(&self, cx: &Cx) -> Vec<Lvl> {
    pub(super) fn instances_here(&self) -> Option<&'a InScope> {
    pub(super) fn instances_that_count(&self, cx: &Cx) -> Vec<Lvl> {
    pub(super) fn is_in_scope(&self, name: TmRef) -> bool {
    pub(super) fn is_seen_outside(&self) -> bool {
    pub(super) fn left_out_of_prints(&self, cx: &Cx, st: &mut Reader<'_, '_>) -> LeftOut {
    pub(super) fn names_in_scope(&self) -> Vec<TmRef> {
    pub(super) fn showing_what_is_not_found_again<T>(
    pub(super) fn shown_whole(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: Val) -> ShownTerm {
    pub(super) fn was_looked_up(
    pub(super) fn what_a_look_up_reads(&self) -> crate::records::Read {
    pub(super) fn with_what_was_looked_up(
    pub(super) found_here: Option<(Vec<Lvl>, Vec<Found>)>,
    pub(super) reads_types_back: std::cell::Cell<bool>,
    pub(super) stopped_in_a_copy: bool,
    Record(RecordId),
    same_node(ts, a, b)
    st.probe_stack();
    Stuck(Rigid, bool),
    Terms(&'s [TmId], &'s (Around<'s>, u32)),
    true
    Unknown,
    unnamed: std::cell::RefCell<Vec<super::NotInScope>>,
    Values(&'s [Val], u32),
    Variable(Lvl),
    Variable(Lvl),
    while let (K::App(f, _), K::App(g, _)) = (ts.get(a), ts.get(b)) {
    while level_of(&k, st, ty).is_none() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    });
    };
    };
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
#[derive(PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Words on the look-up that fills an omitted `⦃x⦄` (spec §4.11a): which candidates fit, and what to write.
/// `ty`, under binders of terms and dimensions, says that a type is a proposition or a set.
/// A head that does not compute.
/// A type or its argument, as far as its heads show: definitions are read through, and nothing is evaluated.
/// Above the levels of any context.
/// An omitted `⦃binder⦄` of `head`, at `at`, that was filled with an application: [`Applied::of`].
/// How an [`Outline`] is read.
/// How many parts of a type are read: by an [`Outline`] and `has_values_apart`.
/// Of `(x y : A) → x ≡ y`, and of `(x y : A) → (p q : x ≡ y) → p ≡ q`: `A`, and how many such pairs there are.
/// What a type ends in, where nothing that is unfolded, solved or assumed further can change that.
/// What the variables of a term stand for, the innermost last.
/// Whether the two terms are made alike at the root, so that their parts stand for each other.
const FAR: u32 = 1 << 23;
const PARTS_READ: u32 = 32;
enum Applied {
enum Around<'s> {
enum Former {
enum Outline {
enum Rigid {
fn go_alike(ts: &Terms, [mut a, mut b]: [TmId; 2]) -> bool {
fn is_a_level(cx: &Cx, st: &mut Reader<'_, '_>, mut ty: Val) -> bool {
fn level_of(k: &KCxt, st: &mut Reader<'_, '_>, goal: Val) -> Option<(Val, u32)> {
impl Applied {
impl Elab<'_> {
impl Outline {
impl Reading {
impl<'a> Elab<'a> {
pub(crate) struct Kept<'a> {
struct Filled {
struct Reading {
type LeftOut = (Vec<(Lvl, bool)>, Vec<Found>);
use antt_terms::syntax::{DefId, Ix, RecordId, SortRef, Terms, Tm as K, TmId};
use antt_text::copy::{Found, Referent};
use antt_text::names::Made;
use crate::ast::{Head, ImplicitBinder, InScope, Tm, TmRef};
use crate::elab::shows::kcx::*;
use crate::matter::implicit_required::{Finding, NotFilled};
use crate::matter::{NamedItem, ShownTerm};
use crate::span::Span;
use super::error::ElabError;
use super::meta::SpineAt;
use super::termmap::same_node;
use super::{Cx, Elab, KernelRef, View, view, view_unless_defined};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
