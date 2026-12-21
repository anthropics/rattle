




































































































                                    && omitted.contains(&it.0)
                                    && rank[&it.0] < rank[&these[k].0]
                                .collect::<Vec<_>>(),
                                .filter(|_| own.contains(&it))
                                .iter()
                                break;
                                it.1 == part
                                m.terms.children(part).iter().filter(|&&it| seen.insert(it)),
                                these.remove(k);
                            (1, self.m.pi_cod(ty, x))
                            (n, self.m.family(ty, dims))
                            );
                            ..within
                            .for_each(|&(face, is, call)| (face, (is, call)).each(&mut held))
                            _ => None,
                            At { tm, ..it }
                            behind
                            dst,
                            if part != these[k].1 && these[..k].iter().any(nearer) {
                            let dims = self.m.run_of(&dims);
                            let dims = Vec::from_iter((depth..depth + n).map(Val::dim));
                            let dom = self.m.pi_dom(ty);
                            let it = m.own_term(b);
                            let nearer = |it: &(_, Tm)| {
                            let t = m.weaken(it, here);
                            let tm = m.zonk(it.cx, it.tm);
                            let x = self.m.variable(depth, dom).1;
                            m.meter.walk(1);
                            m.zonk(here, t)
                            out.told.blanks[b as usize].dead = self.dead_for(BlankId(b));
                            prefix,
                            stamp,
                            todo.extend(
                            todo.push(it.0 as usize)
                            View::CofVar(l) => Some((past(l)?, true)),
                            View::Dim(l) => Some((past(l)?, false)),
                            }
                            };
                        && self.matches.owed.contains(&b)
                        &mut |m: &mut Machine, t, _| Some(m.reduced(t)).filter(|it| *it != t);
                        (boundary.iter())
                        (out.told.atoms).extend(all.map(|it| (Shown(k as u32), it.0, it.1)));
                        (self.told.room, again) = (room, again + 1);
                        );
                        // (what the same call leaves out is told beside it)
                        _ => {
                        _ => {}
                        ahead.each(&mut held);
                        behind.dedup();
                        behind.retain(|it| !on.contains(it));
                        boundary, ahead, ..
                        false => el.m.rewrite(seen, reduced),
                        false => m.quote_at(cx.k, v, ty),
                        Held::Meta(Meta::Blank(b)) => out.met.push(b.0),
                        Held::Shown(it) if !std::mem::replace(&mut wanted[it.0 as usize], true) => {
                        Held::Sym(n) => _ = names.insert(n.0),
                        if it.ty.is_some() {
                        let &(b, _) = these.iter().find(|it| m.shift(it.1, under) == part)?;
                        let (mut todo, mut seen) = (vec![these[k].1], Set::default());
                        let (prefix, dst, stamp) = (src, src, m.stamp());
                        let all = all.into_iter().flatten().filter_map(beyond);
                        let all = Ren {
                        let all = self.unless_it_stops(|el| el.m.atoms_in(v));
                        let beyond = |x| match self.m.view(x) {
                        let face = self.m.clause(s);
                        let face = self.tell_value(out, k, face);
                        let found = self.m.within(SHOWN_STEPS, solution);
                        let it = &out.told.blanks[b as usize];
                        let it = self.with_its_terms(it, at);
                        let mut behind = self.waits_for(b).unwrap_or_default();
                        let parts = ((it.ty, it.solution), (it.behind, (it.origin, it.waits_for)));
                        let past = |l| self.m.level_of_atom(l).checked_sub(cx.depth());
                        let room = SHOWN_IN_ALL >> if refused { 3 } else { 5 };
                        let solution = |m: &mut Machine| {
                        let ty = m.former(ty);
                        let ty = m.type_at(cx.k, l);
                        m.extends(cx.k, it.cx).then(|| (b, m.rebound(it, cx.k)))
                        m.quote(m.outer(cx.k, l), ty)
                        m.read_at(&all, v, ty, src)
                        m.type_text(d)
                        more = src - cx.depth();
                        named.insert(x);
                        names.extend(it.arguments.iter().flatten().map(|it| it.0.0));
                        names.extend(it.unnamed.iter().filter_map(|it| Some(it.1??.0)));
                        names.insert(name.0);
                        on.extend(behind);
                        out.met.extend(beside.remove(&it.at).unwrap_or_default());
                        out.told.shown[k] = self.tell_term(&mut out, shown[k].0, shown[k].1);
                        own.extend(
                        parts.each(&mut |it| more.push(it));
                        self.node_of(out, |m| {
                        self.told.room = 0;
                        Some(m.blank_node_under(b, cx.k, under))
                        Step::Assume { face }
                        Step::Mark(it.map(|t| self.node_of(out, |m| m.zonk(k, t))))
                        Step::Mark(it.map(|t| self.node_of(out, |m| m.zonk(k, t))))
                        these.extend(found.map(|it| (b, it)));
                        told.insert(b.0);
                        true => m.read(&Ren { src, stamp, ..own }, v).ok()?,
                        true => t,
                        View::Ext(n, ..) => {
                        View::Type(l) => break l,
                        waits.extend(guarded.remove(&b).unwrap_or_default());
                        while let Some(part) = todo.pop().filter(|_| omitted.contains(&these[k].0))
                        {
                        }
                        }
                        }
                        }
                        }
                        })
                        };
                        };
                        };
                    && (self.told.refined_levels.iter()).all(|it| it.0 != p - FIRST_BLANK)
                    && let LevelOrigin::StatedByCon { .. } = self.level_origin(p).1
                    && let Some(t) = self.m.within(SHOWN_STEPS, put).flatten()
                    (!unnamed).then_some(val)
                    (*dearest, row.term) = (took, term);
                    (*ty, *value) = read;
                    (_, Some((d, _))) if terms.def(head).is_none_or(|it| it.0 != d) => {
                    (depth, ty) = (depth + n, next);
                    (Some(l), _) if terms.var(head) != Some(cx.index(l)) => {
                    ..
                    .and_then(|x| (src + under - 1).checked_sub(x));
                    .as_ref()
                    .filter(|&b| self.role(b) == Role::StandIn)
                    .filter(|_| !all)
                    .guards
                    .is_some_and(crate::drive::blames_the_text)
                    .map(On::Blank),
                    .map_or(u32::MAX - u32::from(!all), |b| b.0);
                    .or(waited.map(meta)),
                    .stop
                    .var(part)
                    // (a few terms are read once more, with more room)
                    // (no text can write what a look-up leaves out of an instance)
                    // (those first that an earlier text has decided)
                    // (what a nearer call has left out shows through what holds it)
                    _ => continue,
                    _ => continue,
                    _ => false,
                    _ => return None,
                    _ => return None,
                    _ => {}
                    _ => {}
                    at,
                    at,
                    at: site.at,
                    binder,
                    binder: binder.map(|x| (x, self.m.text_of(Name(x.0)))),
                    blank: its,
                    boundary,
                    break;
                    by: by.map(|e| self.tree.at(e)),
                    chosen: self.told.chosen_at.contains(&site.at),
                    continue;
                    continue;
                    continue;
                    cx::Telling::Face(s) => {
                    cx::Telling::Mark(it) => {
                    cx::Telling::NoEntry(var) => Step::NoEntry { var },
                    cx::Telling::OfALeaf(it, at) => {
                    demanded,
                    demanded.extend(on.iter().filter(|it| !own.contains(it)).copied().map(meta));
                    depth += 1;
                    doing,
                    false => p,
                    false => v.meta(),
                    for k in (1..these.len()).rev() {
                    guards: stood.map(blank),
                    HoleIs::Goal {
                    HoleIs::Unreachable(face) => face.each(&mut held),
                    if !std::mem::replace(&mut met[b as usize], true) {
                    if let (1.., (cx, Showing::Value(v, ..))) = (out.told.shown[k].2, shown[k]) {
                    if let On::Blank(b) = it
                    if let Some(x) = self.m.terms.var(tm) =>
                    if let Text::Var(x) = tree[it] {
                    if out.told.shown[k].0 == u32::MAX && some && again < 4 {
                    if self.m.count(shared) == its.depth {
                    in_a_match,
                    it.each(&mut |it| more.push(it));
                    it.kind
                    left.each(&mut held);
                    left: self.showing(cx, Showing::Value(a, of, p.depth)),
                    let (n, next) = match self.m.view(ty) {
                    let (own, stamp) = (Ren::own(cx.k), m.stamp());
                    let (own, stamp) = (Ren::own(cx.k), m.stamp());
                    let (part, at) = (Thing::Position(k), self.origin(its).at);
                    let [term, ty] = it.written(self.m, here).expect("a term").map(|it| {
                    let data = self.m.outer_id(data.0).1;
                    let far = |e| Some(((by.end > no.at.start, *around.get(&e)?), b));
                    let here = self.m.outer(k, depth);
                    let here = |&(b, it): &(_, At)| {
                    let inserted = var.is_none() && candidates.contains(&level);
                    let it = waiting[k].as_ref().expect("once");
                    let its = self.m.row(b).cx;
                    let level = depth - 1 - x;
                    let mut these = Vec::from_iter(these.iter().filter_map(here));
                    let parts = Vec::from_iter(parts.iter().map(|&it| keeping(m, k, it, these)));
                    let reduced =
                    let seen = el.seen_through(t);
                    let shared = self.m.common(its.env.list, cx.k.env.list);
                    let some = !matches!(shown[k].1, Showing::Nothing);
                    let t = match ty == Val::NONE || src > cx.depth() {
                    let t = read(el.m).ok()?;
                    let texts = ty.into_iter().chain([val]).filter(|_| !unnamed);
                    let unnamed = matches!(tree[pat], Pat::Var(x) if !named.contains(&x));
                    let within = Ren { src, stamp, ..own };
                    m.out().remake(t, &parts)
                    m.read_at(&within, v, ty, src).or_else(|_| {
                    match it {
                    near.extend(outward(it.text).find_map(far));
                    next += 1;
                    Node::Blank(id) => out.met.push(id.0),
                    Node::Moved(inner, _) => todo.push(inner),
                    of_a_boundary: matches!(site.late, Late::Boundary),
                    on: on.into_iter().map(meta).collect(),
                    origin,
                    origin,
                    out.rows.insert(key, at);
                    out.told.shown[k] = self.tell_term(&mut out, shown[k].0, shown[k].1);
                    return true;
                    right: self.showing(cx, Showing::Value(b, of, p.depth)),
                    self.open_in_value(p.a, &mut own);
                    self.tell_as(its, at, BlankOrigin::Refined { from, part });
                    self.tell_entry(out, (k, row), level, (var, inserted), hint)
                    self.tell_the_lets_of(&mut out, t, at);
                    self.told.refined_levels.push((p - FIRST_BLANK, from));
                    self.told.shown[k].1 = Showing::AsItIs(t);
                    self.unless_it_stops(|el| _ = unify::give_units(el, 0));
                    shown.push(it.0 as usize);
                    sides: self.sides(site.cx, what, true),
                    Some(m.rewrite(t, &mut |m, part, under| {
                    Some(match seen == t {
                    Some(Sort { data, sort })
                    sort,
                    Step::Bind { name, .. } | Step::Mark(Marked::Argument(name)) => {
                    Step::Mark(Marked::Leaf(it)) => {
                    Step::Rename { var, level }
                    Step::Solved { var, term, ty }
                    steps,
                    steps,
                    steps,
                    term,
                    texts.for_each(|e| names(&mut named, e));
                    Thing::Implicit(x) | Thing::Instance(x) => Some(x),
                    Thing::Implicit(x) | Thing::Instance(x) => Some(x),
                    Thing::Implicit(x) | Thing::Instance(x) => Some(x),
                    todo.extend(terms.kids(t).map(|(kid, binds)| (kid, under + binds)));
                    true
                    true => asked,
                    true => self.m.open_in(v) != values::Open::Nothing,
                    ty = self.m.force(ty);
                    ty: (p.ty).map(|ty| self.showing(cx, Showing::Value(ty, Val::NONE, p.depth))),
                    var,
                    View::Call(.., xs) => (xs.iter().map(|x| self.m.to_call(x))).any(|x| x.waits()),
                    wanted_waits.push(k);
                    whose,
                    why,
                    {
                    || goals.contains(&b.0)
                    || waited.is_some(),
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } => {
                    })
                    })
                    }))
                    });
                    };
                    };
                    };
                !refused && !self.guessing || made.stop.as_ref().is_some_and(Finding::is_late);
                && !self.group_holds(crate::text::UNFOLD),
                && !self.mode.hovers
                && (self.looks).may_be_meant(sort, self.tree.name(info.name), near)
                && in_part.insert(from.0)
                && let CannotInfer::NotDeterminedByTheWhereBlock { open, .. } = it
                && let Some(entry) = out.put_off.remove(&k)
                && made
                && named.remove(&(depth - 1 - level))
                (_, _, Named::Told(n), _) => match self.names.telling(n).1.clone() {
                (_, None, ..) => {
                (_, Some(var), ..) => Step::OutOfReach { var },
                (_, Some(var), it @ Named::Term { .. }, _) => {
                (_, Some(var), Named::Level(level), _) => Step::Rename { var, level },
                (_, Some(var), Named::Term { tm, depth, .. }, _)
                (_, var, Named::Level(level), hint) if level == depth => {
                (found, (head, binder)).each(&mut held);
                (it.owed, it.ty, it.behind) = (false, None, None);
                (it.ty, it.lets, it.owed) = (ty, cx.depth() - its.depth, true);
                (it.ty, it.solution) = (Some(both.0), Some(both.1));
                (out.told.fits).push((blank(b), self.show_solution(b)));
                (out.told.served.iter().flatten()).for_each(|it| wanted[it.0 as usize] = true);
                (self.tell_value_at(out, cx.k, v, ty), at, 0)
                (shows, false) => (shows, short_of_a_seal(m, ty)),
                (shows, true) => (shows, m.force(ty)),
                (t.map_or(u32::MAX, |t| self.put_shown(out, t)), at, more)
                (u32::MAX, Some(u32::MAX))
                (what, self.m.solution(b))
                *b = BlankId(from.0);
                ..Ren::own(values::Cx::empty(cx.k.env.lv))
                .calls
                .collect();
                .filter(|it| some_open && !it.1.2);
                .filter_map(|k| waiting[k].take())
                .flat_map(|it| [(it.a, it.depth), (it.b, it.depth)]);
                .into_iter()
                .is_some_and(|e| matches!(self.tree[e], Text::Call(_)));
                .iter()
                .map(|v| self.show_below(cx, v, it.depth.max(cx.depth())));
                .text
                .zip(&out.told.level_blanks)
                // (a blank at a type with one element hides nothing of what two sides compute to)
                // (a case whose faces are owed is shown through)
                // (a name that is out of reach here)
                // (the side that held the blank comes first)
                // (with the names that are defined there)
                0
                _ => continue,
                _ => continue,
                _ => m.zonk(k, t),
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                _ => return None,
                _ if row == 0 => break (None, 0),
                all.push((of, term.map_or(0, |_| took), row));
                all.push(SolvedLate {
                all[k].steps += until.saturating_sub(since.max(end));
                antt_tree::ids::Level { n, params }
                at,
                b = BlankId(from.0);
                b = BlankId(from.0);
                b = BlankId(from.0);
                behind: (self.behind(b).filter(|_| waits)).map(|t| self.show_tm(cx, t)),
                beside.entry(it.at).or_default().push(b);
                blanks
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                dead: Vec::new(),
                dst,
                el.eval(cx, seen)
                end = end.max(until);
                failed: waits && self.has_failed(b),
                for b in near.iter().take(16).map(|it| BlankId(it.1)) {
                for it in more {
                guarded.entry(whose).or_default().push(k);
                Held::Level(_) | Held::Meta(_) => {}
                Held::Meta(Meta::Blank(b)) => out.met.push(b.0),
                Held::Shown(it) => wanted[it.0 as usize] = true,
                Held::Sym(n) => _ = names.insert(n.0),
                HoleIs::Goal {
                if !these.is_empty()
                if let (Late::Boundary, Ok(Problem::Pair(_))) = (&site.late, what) {
                if let (Late::Boundary, Ok(Problem::Pair(p))) = (&site.late, what) {
                if let BlankOrigin::Written | BlankOrigin::Implicit { .. } = it.what {
                if let Held::Shown(it) = it {
                if let Node::Var(_) = m.node(t) {
                if let NoteKind::Call(OfACall::Left(left)) | NoteKind::NeverHolds(left, ..) =
                if let Some((p @ FIRST_BLANK.., 0)) = self.m.terms.atom(l)
                if let Some(its) = stated(self, arg) {
                if let Some(k) = waits.pop() {
                if let Step::Bind { ty, value, .. } = &mut out.told.steps[k as usize].1 {
                if made.stop.as_ref().map(Finding::kind) == Some(Kind::TypeMismatch) {
                if near && used.contains(&var) {
                if took > *dearest && term.is_some() {
                Implicit { binder: x, .. } | Field { field: x, .. } => match x {
                Implicit { binder: x, .. } | Field { field: x, .. } => match x {
                Implicit { binder: x, .. } | Field { field: x, .. } => match x {
                it.1.owed && (all || it.1.origin == BlankOrigin::Hole) || it.1.solution.is_some()
                it.of.each(&mut held);
                it.one_of_many = it.owed && !few && it.origin == BlankOrigin::Written;
                k = self.names.telling(n).0;
                Later::InParts(work) => work(self, made),
                Later::Pattern(..) => unreachable!("taken out"),
                Later::Work(work) => _ = self.unless_it_stops(|el| work(el, made)),
                left: self.show_level(a),
                let (at, on_behalf) = (self.origin(by).at, None);
                let (cx, its) = (self.origin(b).cx, self.m.row(b).cx);
                let (cx, Showing::Value(v, ty, depth)) = self.told.shown[k] else {
                let (from, on_behalf) = (blank(on), None);
                let (it, ty, at) = (self.m.own_term(b), self.m.row(b).ty, self.origin(b).at);
                let (mut demanded, mut own) = (Vec::new(), Vec::new());
                let (mut depth, mut ty) = (self.m.row(b).cx.depth, self.m.row(b).ty);
                let (of, level) = (Meta::Blank(blank(b)), self.show_level(level));
                let (place, of) = (info.at, Vec::new());
                let (steps, of) = (took, whose);
                let (wanted, found) = (self.show(site.cx, whole.b), self.show(site.cx, whole.a));
                let [a, b] = if turned { [p.b, p.a] } else { [p.a, p.b] };
                let all = all || it.on.iter().any(tried);
                let asked = crate::unify::as_it_stood(self, p);
                let b = (self.blank(it.cx, it.is[0], it.at, it.what, Role::Free)).0;
                let binder = binder.map(|x| (x, self.m.text_of(Name(x.0))));
                let both = (self.show(cx, self.m.row(b).ty), self.show_solution(b));
                let cx = if whole { cx } else { self.with_values(cx, its) };
                let cx = self.with_values(self.origin(b).cx, it.cx);
                let cx = self.with_values(self.origin(b).cx, self.m.row(b).cx);
                let it = &mut out.told.blanks[b.0 as usize];
                let it = &mut out.told.blanks[b.0 as usize];
                let it = m.own_term(b);
                let it = self.origin(BlankId(b));
                let its = match (level.filter(|&l| l < cx.depth()), terms.def(part)) {
                let kind = NoteKind::VariableLikeAConstructor {
                let l = self.m.solved_level(l);
                let l = self.m.solved_level(l);
                let level = loop {
                let level = terms
                let mut holds = |v: Val| match waits {
                let mut more = 0;
                let mut more = Vec::new();
                let mut next = 0;
                let mut of_a_call = |v| match self.m.view(v) {
                let mut read = |m: &mut Machine| {
                let mut these = Vec::new();
                let n = self.m.terms.level_constant(l);
                let of = p.ty.unwrap_or(Val::NONE);
                let omitted = Vec::from_iter(these.iter().map(|it| it.0).filter(omitted));
                let omitted = |b: &BlankId| self.origin(*b).what != BlankOrigin::Written;
                let outside = asked.depth < p.depth;
                let p = match waits || outside || of_a_call(asked.a) || of_a_call(asked.b) {
                let params = self.m.terms.level_pairs(l).collect();
                let put = |m: &mut Machine| {
                let read = self.terms_of_an_entry(out, entry, level);
                let row = OwnWork {
                let seen = el.m.shared_again(seen, cx.depth());
                let src = depth.max(cx.depth());
                let steps = 0;
                let t = self.unless_it_stops(through).flatten();
                let through = |el: &mut Self| {
                let tried = |on: &Meta| named.contains(on);
                let turned = holds(p.b) && !holds(p.a);
                let ty = self.quote(cx, ty);
                let ty = Some(self.show(cx, self.m.row(b).ty));
                let v = self.through_cases(cx, v);
                let whole = self.is_as_it_was_made(b);
                let whose = it
                let whose = None;
                lets: there.depth() - its.depth,
                m.zonk(it.cx, it.tm)
                match &it.is {
                match step {
                match terms.node(t) {
                met.push(it.what);
                named |= ends(its) == former;
                named.insert(value, level);
                named.push(*open);
                Node::Blank(id) if these.contains(&id.0) => t,
                Node::Data(d, ..) => Some((false, d.0)),
                Node::Def(d, _) => gone.get(&d).copied(),
                Node::Rec(_, parts) if !these.is_empty() => {
                Node::Record(r, _) => Some((true, r.0)),
                None
                None
                None => all.push(SolvedLate {
                None => todo.push((key, k)),
                None => {}
                None if terms.loose(t) > under && seen.insert((t, under)) => {
                one_of_many: false,
                open |= matches!(m.node(part), Node::Blank(id) if id == b);
                origin,
                out.by_forms.insert(b.0);
                out.here = (next, 0);
                out.here.1 = more;
                out.met.push(b.0);
                out.put_off.insert(out.told.steps.len() as u32, (k, row));
                out.told.served = std::mem::take(&mut self.told.served);
                owed: wanted && !matches!(self.role(b), Role::Dropped | Role::Unknown)
                prefix,
                return false;
                return it;
                return None;
                return of_a_term(wanted, found, why).at(site.at);
                return;
                right: self.show_level(b),
                row = self.names.row(row).0;
                row.steps += took;
                self.left_of_a_family();
                self.looks.felt(crate::limit_of(it));
                self.m.read_to_show();
                self.m.solve(b, it.is[1], None);
                self.origin(*b).what
                self.origin(b).what
                self.origin(b).what
                self.origin(b).what
                self.origin(b).what,
                self.owe_term(cx, [it.tm, ty], at, false);
                self.settle_for_words(Since::default());
                self.tell_as(b, at, BlankOrigin::Pruned { from, on_behalf });
                self.tell_as(b, at, BlankOrigin::Pruned { from, on_behalf });
                self.tell_as(its, at, what);
                self.told.holes.push(it);
                self.told.in_hand = Some(it.call);
                self.told.solved_at.insert(b.0, it.by);
                self.told.warnings.push(Note { place, kind, of });
                several.insert(var);
                SidesThatWaited::Universe { of, level }
                SidesThatWaited::Values {
                solution: None,
                solved_at: self.told.solved_at.get(&b.0).copied(),
                Some(&known) => break (known, depth),
                Some(BlankId(from.0))
                Some(it) => it.steps = it.steps.max(steps),
                Some(View::Data(data, sort, ..)) => {
                Some(x) => named.extend(x.checked_sub(under)),
                src,
                stamp,
                std::iter::successors(Some(inner.last_row()), |&r| Some(self.names.row(r).0));
                t = cod;
                t = of;
                Text::App(..) => Some(e),
                Text::Let { pat, ty, val, .. } => {
                todo.extend(terms.kids(t).map(|it| it.0));
                told.insert(var);
                tree.tms()
                tree.walk(e, |it| {
                ty: typed.then(|| self.show(there, self.m.row(b).ty)),
                TypeMismatch::ComparisonFailedAfterWaiting { pair, reason }.at(site.at)
                unreachable!("of a pattern")
                Vec::from_iter(solved.map(|it| (it.0, self.m.level_param(FIRST_BLANK + it.0))));
                waiting.push(Some(Waiting {
                waits_for: (waits.then(|| self.waits_for(b).and_then(first)).flatten())
                while let Some(&it) = on.get(next) {
                Written => None,
                Written => None,
                Written => None,
                Written | Implicit { .. } | Field { .. }
                {
                {
                {
                {
                || ty.meta() && self.m.within(SHOWN_STEPS, reads) != Some(true));
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if let Some((t, at)) = out.read.pop() {
                } else if let Some(b) = out.met.pop() {
                } else if let Some(k) = todo.pop() {
                } else {
                } if *its == blank(b) => Some(boundary),
                })
                }));
                }),
                });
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
            && (self.mode.asked.fillings.is_some()
            && decided.iter().all(called)
            && row.cx.depth < origin.cx.k.bound
            && row.dead().is_empty()
            (0..self.tree.tms()).any(|e| matches!(self.tree[TmId::new(e)], Text::Let { .. }));
            (b.0, since, until)
            (cx, at, what, steps)
            (depth, out.here) = (before, (at, 0));
            (expected, own, crate::drive::as_told(trial))
            (it.ty, it.solution) = (Some(both.0), Some(both.1));
            (levels.filter(|it| few || !of_a_type(it))).for_each(|it| it.each(&mut held));
            (made.filled.iter()).for_each(|it| (it.term, it.origin).each(&mut held));
            (made.hovers.iter().flat_map(Hover::shown)).for_each(|it| it.each(&mut held));
            (out.told.ahead.iter()).for_each(|it| it.1.each(&mut held));
            (out.told.fits.iter()).for_each(|it| it.1.each(&mut held));
            (out.told.level_blanks).push((at, origin, self.m.level_is_open(p)));
            (out.told.refined_levels).retain(|it| out.told.level_blanks[it.0 as usize].2);
            (seen != t).then(|| {
            (self.ambient(it.cx).header == 0).then_some((it.at, it.what, binder))
            (self.told.holes, self.told.notes, self.told.later) = Default::default();
            (self.told.hovers, self.told.served, self.told.of_calls) = Default::default();
            (self.told.later).push(Later::Pattern(var, ty, [in_a_match, opens]));
            (self.told.room, self.told.roomy) = (SHOWN_IN_ALL >> 5, self.told.roomy + 1);
            );
            );
            ..row
            ..Telling::default()
            .and(self.told.again)
            .collect::<Vec<_>>()
            .filter(|&b| self.is_open(b));
            .filter(|&l| self.m.entry_at(k, l) == Entry::Let)
            .filter(|it| Some(it.1) != types.map(|it| it.1));
            .find_map(|it| match &mut it.1.is {
            .flat_map(|it| std::iter::once(it).chain(&it.also))
            .holes
            .iter()
            .iter_mut()
            .map(BlankId)
            .stop
            // (a `let` may hold a form's constant, which is shown by its name)
            // (a context may have been cut, or have grown by entries that no row tells of)
            // (a let counts if the form around the refusal names it, be it through other lets)
            // (a term whose check the refused comparison has settled is shown as itself)
            // (and the blanks that stand as types, if they are few: each brings its context)
            // (at types that are computed, a near spelling counts only if they come to one; the very spelling goes first)
            // (beside a refusal only the holes are listed, and what its terms and theirs reach)
            // (served calls only say how other terms are written)
            _ => BoundaryMismatch::BoundaryConditionFailedAfterWaiting { pair, reason }.at(site.at),
            _ => None,
            _ => None,
            _ => return ty,
            _ if ty.waits() => ty = m.step(ty),
            again: again.map(|it| it.1),
            alike && self.role(b) != Role::Dropped
            at = self.tell_unnamed(out, at, k, depth..before);
            at = Some(out.told.steps.len() as u32 - 1);
            at = Some(out.told.steps.len() as u32 - 1);
            at: (self.told.comparing.map(|it| it.1).or(in_hand)).or(self.told.stands_at),
            bound.extend(sort.map(|sort| (var, sort, in_a_match, shows)));
            by_need: made.holes.is_empty()
            call && inside && it.what == BlankOrigin::StandIn
            comparing: types.map(|(cx, _, _, [a, b])| (self.show(cx, b), self.show(cx, a))),
            Component { from, .. } | Pruned { from, .. } | Refined { from, .. } => {
            computing,
            crate::unify::contract_to_tell(self);
            dear.extend((opens && head.is_none()).then_some(var));
            doing: self.told.doing,
            el.by_closed_lets(&mut out.sizes, k, t)
            el.m.rewrite(side, &mut |m, part, under| {
            el.tree.calls() > 0 && both.into_iter().any(|v| el.first_open(v).is_some())
            else {
            end: first.end.max(last.end),
            Err([a, b]) => SidesThatWaited::Levels {
            Err(Stopped::Broke) => None,
            Err(Stopped::Limit(it)) => {
            false
            false => cx,
            false => cx,
            false => one(self, stated, ty, Val::NONE),
            false => put(self.m, &out.gone, t),
            false => self.terms_of_an_entry(out, (k, row), level),
            false => Vec::new(),
            for &(_, since, until) in these {
            for &(found, _, [head, binder]) in out.told.looked_up.iter().filter(|_| refused) {
            for &l in self.m.terms.levels(lv.levels()) {
            for (&b, by) in self.told.solved_at.sorted() {
            for (_, it) in &self.told.holes {
            for (_, step) in &out.told.steps {
            for (b, it) in (0..).zip(&out.told.blanks).filter(|it| it.1.owed && !all) {
            for (it, _) in out.told.blanks.iter_mut().zip(met).filter(|it| !it.1) {
            for (k, arg) in (0..).zip(args.iter()) {
            for (k, it) in waiting.iter().flatten().enumerate() {
            for (what, site, why, mut on, (stood, by)) in self.still_waiting(Since::default()) {
            for it in &self.told.notes {
            for k in shown {
            form.into_iter().for_each(|e| names(&mut named, e));
            former.is_some() && sides.any(|(v, depth)| names(el, former, v, depth))
            found.ok()?
            head => return matches!(head, Node::Data(..) | Node::Record(..) | Node::Pi(..)),
            holds
            HoleIs::Goal { blank, .. } => Some(blank.0),
            HoleIs::Unreachable(_) => None,
            if !(omitted(b) && omitted(by) && self.m.is_wanted(b) && self.m.solution(by).is_some())
            if !ended || self.told.guessed.is_empty() {
            if !refused {
            if !shows && *first.entry(var).or_insert(sort) != sort {
            if !told.contains(&var)
            if closed && size(self.m, sizes, value) > 1 {
            if found.is_some_and(|t| self.is_a_forms_call(t)) {
            if it.by.end <= at.start && !met.contains(&it.what) && holds(it.call) {
            if k == all.len() {
            if let (TypeOfBinder { .. }, at) = (self.origin(b).what, self.origin(b).at) {
            if let Named::Told(n) = named {
            if let Some(&it) = known.get(&t) {
            if let Some(its) = stated(self, v) {
            if let Some(Matter::CannotInfer(it)) = made.stop.as_ref().map(|it| &it.matter)
            if let Step::Bind { .. } = out.told.steps[k as usize].1
            if made.stop.is_some() && !self.told.holes.iter().any(|had| had.0 == it.0) {
            if self.ambient(cx).header != 0 {
            if self.m.is_given_up(b) || self.ambient(self.origin(b).cx).header != 0 {
            if self.mode.asked.fillings.is_none() {
            if self.origin(b).what != BlankOrigin::Written || self.m.solution(b).is_none() {
            if self.role(b) == Role::Free && self.m.solution(b).is_some() {
            if self.told.solved_at.is_empty() {
            if self.wording
            if terms.hole(t) && out.seen.insert(t) {
            if ty.tag() == values::Tag::Pi && open.contains(&b) {
            if wanted.contains(&true) || !out.met.is_empty() || !waiting.is_empty() {
            if whole.ty.is_none() && whole.depth == site.cx.depth() {
            if written && self.m.solution(b).is_some() && told.insert(b.0) {
            inserted,
            it
            its = one(self, stated, ty, Val::NONE);
            known.insert(t, it);
            Late::Types | Late::Result => {
            let (around, mut near) = (Map::from_iter(around.zip(0..)), Vec::new());
            let (at, origin) = (self.origin(b).at, self.origin(b).what);
            let (at, origin) = self.level_origin(p);
            let (b, mut end) = (BlankId(these[0].0), 0);
            let (b, Some(from)) = (BlankId(b.0), by) else {
            let (before, value) = (self.m.outer(k, level), self.m.at_level(k.env, level));
            let (BlankOrigin::Implicit { .. } | BlankOrigin::Field { .. }, Some(v)) =
            let (by, mut open) = (BlankId(from.0), Vec::new());
            let (cx, at, origin) = (self.origin(b).cx, self.origin(b).at, self.origin(b).what);
            let (cx, at, what) = *named.get(&b.0).unwrap_or(&(own.cx, own.at, own.what));
            let (here, its) = (self.site().at, it.at);
            let (its, free) = (self.m.row(b).cx, self.role(b) == Role::Free);
            let (mut met, mut again) = (vec![false; out.told.blanks.len()], 0);
            let (mut waiting, mut wanted_waits) = (Vec::new(), Vec::new());
            let (mut wanted, mut names) = (vec![false; self.told.shown.len()], Set::default());
            let (Ok(side), mut named, mut open) = (el.m.read(&all, v), false, false) else {
            let (outer, _, named, _) = self.names.row(row);
            let (place, kind, of) = (tree[var].at, NoteKind::VariableAtADearType(var), Vec::new());
            let (prefix, dst, stamp) = (src, src, el.m.stamp());
            let (shows, head) = head.flatten().unzip();
            let (ty, term) = (self.m.force(self.m.row(by).ty), self.m.own_term(by).tm);
            let (what, at, from) = (self.origin(b).what, self.origin(b).at, blank(b));
            let (whole, site) = (unify::from_its_start(self, part), self.site().clone());
            let [own, expected] = it
            let [ty, body] = both.map(|it| put(self.m, &out.gone, it));
            let alike = places.get(&it.at).is_some_and(|all| all.contains(&it.what));
            let all =
            let all = m.terms.kids(t).map(|it| size(m, known, it.0));
            let all = Ren {
            let around = outward(no.text).filter_map(|e| match tree[e] {
            let before = self.names.depth_before(row);
            let before = self.names.depth_before(row);
            let beside = self.m.meter.beside(u64::MAX);
            let binder = binder.map(|x| (x, self.m.text_of(Name(x.0))));
            let binder = match it.what {
            let binder = match origin {
            let binder = match origin {
            let binds = |&row: &u32| matches!(self.names.row(row).2, Named::Level(_));
            let both = (self.show(cx, self.m.row(b).ty), self.show_solution(b));
            let both = [el.m.type_at(k, level), el.m.at_level(k.env, level)];
            let both = [served, call].map(|t| self.show_tm(cx, t));
            let call = it
            let closed = self.m.terms.loose(value) == 0 && !self.m.terms.rooted(value);
            let cx = self.with_values(self.origin(b).cx, self.m.row(b).cx);
            let depth = self.names.depth_at(row);
            let ended = made.stop.is_none() && made.unsolved.is_empty();
            let few = all || levels.clone().filter(|it| of_a_type(it)).count() <= A_FEW_TYPES;
            let first = |all: Vec<On>| all.first().copied().map(meta);
            let form = outward(no.text).find(|&e| tree.at(e) != no.at).or(no.text);
            let former = ends(el.quote(cx, ty));
            let found = (self.m).catch(|m| m.never_finished(first, (it.0.depth(), it.3), trial));
            let found = self.m.within(SHOWN_STEPS, |m| {
            let head = self.unless_it_stops(|el| el.m.within(HEAD_WORK, look));
            let info = self.tree[var];
            let inside = here.start <= its.start && its.end <= here.end;
            let it = &mut out.told.blanks[b.0 as usize];
            let it = all.fold(1, u64::saturating_add);
            let it = self.origin(*b);
            let it = self.origin(b);
            let it = self.origin(b);
            let k = *known.entry(key).or_insert(all.len());
            let key = (at.start, at.end, binder.map(|x| x.0));
            let key = (row, self.m.types_of_the_first(k, depth));
            let Later::Pattern(var, ty, [in_a_match, opens]) = it else {
            let level = out.depths[k as usize].wrapping_sub(1);
            let levels = out.told.level_blanks.iter().map(|it| &it.1);
            let levels = std::mem::take(&mut self.told.levels);
            let list = |(at, all): (_, Vec<_>)| (at, all.into_iter().map(&mut level).collect());
            let listed = (0..).zip(&out.told.blanks).filter(listed).map(|it| it.0);
            let listed = |it: &(u32, &BlankTold)| {
            let lists = lists.into_iter().filter(|_| some_open);
            let lists = std::mem::take(&mut self.told.level_lists);
            let look = |m: &mut Machine| match (shows_its_former(m, ty), opens) {
            let meter = std::mem::replace(&mut self.m.meter, beside);
            let mut beside = Map::<Place, Vec<u32>>::default();
            let mut guarded = Map::<u32, Vec<usize>>::default();
            let mut held = |it| match it {
            let mut holds = false;
            let mut level = |l| {
            let mut named = Set::default();
            let mut named = Vec::new();
            let mut shown = Vec::new();
            let mut sides = pairs
            let mut todo = Vec::from_iter((0..shown.len()).rev().filter(|&k| wanted[k]));
            let mut up =
            let mut waits = guarded.remove(&u32::MAX).unwrap_or_default();
            let name = self.tree.name(self.tree[var].name);
            let names = |named: &mut Set<Var>, e| {
            let near = in_a_match && (shows || !several.contains(&var)) && !exact.contains(&var);
            let of_a_type = |it: &LevelOrigin| matches!(it, LevelOrigin::UniverseOf(_));
            let of_calls = self.told.of_calls.iter().cloned().flatten();
            let omitted = |b| matches!(self.origin(b).what, BlankOrigin::Implicit { .. });
            let opens = compiled || name.starts_with(|c: char| c.is_ascii_uppercase());
            let own = self.origin(b);
            let rank = Map::from_iter(near.iter().take(16).map(|it| (BlankId(it.1), it.0)));
            let row = up.find(binds).expect("a row binds the `let`");
            let seen = el.seen_through(t);
            let shown = std::mem::take(&mut self.told.shown);
            let shows = shows == Some(true);
            let solved =
            let solved = (0..)
            let some_open = out.told.level_blanks.iter().any(|it| it.2);
            let sort = match head.map(|it| self.m.view(it)) {
            let spelled = |n| (Sym(n), self.m.text_of(Name(n)).into());
            let step = match self.names.row(row) {
            let step = self.tell_entry(out, (k, 0), level, (None, false), x);
            let t = el.m.quote_at(k, v, ty);
            let t = el.quote(cx, v);
            let there = if whole { cx } else { self.with_values(cx, its) };
            let ty = el.m.former(ty);
            let typed = self.m.solution(b).is_none() || in_part.contains(&b.0);
            let v = el.m.open(v);
            let v = self.m.open(v);
            let value = self.m.quote(before, value);
            let View::Blank(b, _) = el.m.view(v) else {
            let View::Data(_, _, lv, args) = self.m.view(v) else {
            let waited = self.told.waited_for.get(&b.0).copied();
            let waits = self.role(b) == Role::StandIn && wanted;
            let wanted = self.m.is_wanted(b);
            let whole = typed && free && self.is_as_it_was_made(b);
            let whole = whole || typed && self.has_lost_its_last(b);
            let written = matches!(
            let x = self.m.name("x");
            loop {
            m.deeper();
            m.meter.probe();
            m.rewrite(t, &mut |m, part, _| match m.node(part) {
            made.stop.each(&mut held);
            match all.iter_mut().find(|it| (it.at, it.origin) == (at, origin)) {
            match it {
            match m.node(t) {
            match out.rows.get(&key) {
            match terms.node(terms.head_of(t)) {
            match terms.var(t) {
            matches!(el.origin(b).what, StatedByCon { .. } | TypeOfBinder { .. }).then_some(b)
            name: sym(hint),
            named && !open
            near.sort_unstable();
            next = out.told.steps[k as usize].0;
            no.matter.each(&mut |it| {
            Node::Def(next, _) => d = next,
            None => el.tell_value_at(out, before, v, of),
            None => self.showing(cx, Showing::Nothing),
            None => {
            None;
            of_calls.for_each(|k| held(Held::Shown(Shown(k as u32))));
            Ok(it) => it,
            Ok(Problem::Pair(p)) => {
            Ok(Problem::Sort(b)) => {
            On::Blank(b) => self.origin(b).at,
            On::Blank(b) => u8::from(self.origin(b).what != BlankOrigin::Written),
            On::Level(_) => 2,
            On::Level(p) => self.level_origin(p).0,
            open.extend(
            out.depths.push(depth);
            out.depths.push(level + 1);
            out.gone.insert(d, self.mk(Node::The(ty, body)));
            out.here = (at, 0);
            out.met.extend(listed.collect::<Vec<_>>());
            out.read.push((t, out.here));
            out.rows.insert(key, at);
            out.told.ahead = std::mem::take(&mut self.told.ahead);
            out.told.blanks.push(BlankTold {
            out.told.level_lists = lists.map(list).collect();
            out.told.levels = levels.into_iter().map(level).collect();
            out.told.looked_up = std::mem::take(&mut self.told.looked_up);
            out.told.names = names.sorted().into_iter().map(spelled).collect();
            out.told.narrowed = std::mem::take(&mut self.told.narrowed);
            out.told.narrowed.each(&mut held);
            out.told.narrowed.retain(|_| refused);
            out.told.of_holes = std::mem::take(&mut self.told.of_holes);
            out.told.refined_levels = std::mem::take(&mut self.told.refined_levels);
            out.told.refined_levels.each(&mut held);
            out.told.shown = vec![(u32::MAX, None, 0); shown.len()];
            out.told.solved_levels = solved.into_iter().map(|(k, l)| (k, level(l))).collect();
            out.told.steps.push((at, step));
            out.told.steps.push((at, step));
            out.told.waiting = wanted_waits
            places.entry(it.at).or_default().push(it.what);
            return false;
            return None;
            return say(self, reason);
            return t;
            return v;
            return Vec::new();
            return;
            row = outer;
            row = self.names.row(row).0;
            self.decided_near(made, &mut out);
            self.found_before(made.stop.as_ref());
            self.items.writer.asked.push(t);
            self.looks.passes(antt_tree::looks::Door::Showing);
            self.m.meter = meter;
            self.m.open_blanks_of(term, &mut open);
            self.m.terms,
            self.solved_by_forms(&mut out);
            self.takes_the_hovers_kept_aside();
            self.tell_blanks(&mut out);
            self.told.lets.insert(row, (ty, value));
            self.told.narrowed.push((blank(b), on_behalf.map(blank)));
            self.told.places.push(at);
            self.told.room = 0;
            self.told.served.push(both);
            self.told.warnings.push(Note { place, kind, of });
            self.was_dear(doing, whose, took, made);
            self.what_would_fit(&mut out);
            Set::default(),
            Set::default(),
            Showing::AsItIs(t) => (self.put_shown(out, t), at, 0),
            Showing::Nothing => (u32::MAX, at, 0),
            Showing::Term(t) => (self.node_of(out, |m| m.zonk(cx.k, t)), at, 0),
            Showing::Value(v, ty, depth) if depth <= cx.depth() => {
            Showing::Value(v, ty, src) => {
            Some((_, dearest, row)) => {
            Some((cx, t)) => self.show_tm(cx, t),
            Some(m.out().var(k.depth + under - 1 - named.get(&part)?))
            Some(t) => el.node_of(out, |m| keeping(m, before, t, &these)),
            start: first.start.min(last.start),
            stated: is_let && self.told.lets.get(&row).is_some_and(|it| it.0.is_some()),
            steps: steps.max(self.told.steps_of_the_call),
            sum += steps;
            Text::Var(x) => Some(x),
            tree.kids(call, |kid| holds |= tree.at(kid) == at);
            tree.kids(e, |kid| above[kid.ix()] = Some(e));
            true => self.before_the_argument(cx, name),
            true => self.belonging_to_holes(own_text),
            true => self.mark_cx(cx, Marked::Argument(sym(name))),
            true => t,
            true => u32::MAX,
            true => {
            ty,
            value,
            var,
            vec![(t, more)],
            View::Call(d, ..) if m.is_sealed(d) => return ty,
            wanted_waits.sort_unstable();
            while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } =
            while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } =
            while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } =
            while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } =
            while let Node::Pi(_, cod) = terms.node(t) {
            while let Node::Proj(of, _) = m.node(t) {
            while self.names.depth_at(row) > before {
            whose: of.and_then(whose),
            with_blanks: types.is_some_and(|it| it.3.iter().any(|v| v.meta())),
            work(self)
            {
            {
            {
            {
            {
            {
            {
            {
            {
            |it: &&(Var, Sort, _, _)| looks.may_be_meant(it.1, tree.name(tree[it.0].name), false);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            });
            });
            });
            });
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
        (_, true) => first,
        (its, value.map(|v| one(self, term, v, ty)))
        (k, row): (values::Cx, u32),
        (k, row): (values::Cx, u32),
        (made.hovers, made.filled) = self.hovers_worked_out(&asking);
        (made.hovers, made.filled, made.found_again) = Default::default();
        (made.told, made.shown, made.untold) = (Default::default(), Vec::new(), Some(met));
        (self.late(Ok(problem), why)).decided_by(decided.into_iter().map(blank).collect())
        (self.told.holes).retain(|it| reached(&it.1) || told.insert(it.0));
        (these.into_iter()).fold(cx, |cx, l| self.mark_cx(cx, Marked::SectionsPlace(l)))
        (true, false) => last,
        (var, inserted): (Option<Var>, bool),
        );
        // (a blank may have no reading at what a match has left behind)
        // (a call's words go through what is open in its sight)
        // (a name for a part of a variable is written in the part's place)
        // (a refusal can be that of a trial, which had met them)
        // (a text that is read more than once has a blank for each reading, and one term is to serve them all)
        // (a variable that the text goes on to use was meant as one)
        // (an editor is told of each node, so the pieces are bounded one by one)
        // (each names earlier ones alone)
        // (nor has what is dead, where texts are read to be written)
        // (these stand though the telling is stopped)
        // (what has waited for the tactics among its arguments alone is told as if they had come first)
        ];
        _ => Place {
        all
        all
        all.dedup();
        all.extend((0..self.m.blanks_made()[0]).map(BlankId).filter(again));
        all.into_iter().take(5).map(row).collect()
        all.retain(|_| 100 * sum >= steps);
        all.retain(|it| 100 * it.steps >= steps.max(10_000));
        all.sort_by_key(|it| (std::cmp::Reverse(it.steps), it.at));
        all.sort_by_key(|it| std::cmp::Reverse(it.2.steps));
        all.sort_by_key(|it| std::cmp::Reverse(it.steps));
        all.sort_unstable_by_key(|b| b.0);
        all.truncate(10);
        all.truncate(5);
        apart.inspect(|&it| self.m.meter.back(it));
        at
        b: BlankId,
        decided.retain(|b| written(b) && self.told.solved_at.contains_key(&b.0));
        el.told.of_calls.push(from..el.told.shown.len());
        fn keeping(m: &mut Machine, k: values::Cx, t: Tm, these: &Set<u32>) -> Tm {
        fn size(m: &mut Machine, known: &mut Map<Tm, u64>, t: Tm) -> u64 {
        for (b, by) in self.told.narrowed.clone() {
        for (b, on) in std::mem::take(&mut self.told.types_that_wait) {
        for (cx, at, origin, steps) in each.filter(|it| lets && it.3 >= values::LARGE_SOLUTION) {
        for (d, both) in std::mem::take(&mut self.told.withdrawn) {
        for (key @ (row, _), k) in todo.into_iter().rev() {
        for (var, sort, in_a_match, shows) in bound {
        for b in &mut all {
        for b in (0..blanks).map(BlankId) {
        for b in (0..blanks).map(BlankId) {
        for b in (0..self.m.blanks_made()[0]).map(BlankId) {
        for b in all {
        for b in all {
        for b in told.sorted().into_iter().map(BlankId) {
        for e in (0..above.len()).map(TmId::new) {
        for it in all.into_iter().rev() {
        for it in all.iter().map(|&b| self.origin(b)) {
        for it in std::mem::replace(&mut self.told.later, patterns) {
        for it in std::mem::take(&mut self.told.dropped) {
        for it in Vec::from_iter(self.told.later.extract_if(.., of_patterns)) {
        for level in (0..k.depth)
        for level in levels {
        for mut b in (0..blanks).map(BlankId).filter(|&b| self.m.is_wanted(b)) {
        for no in made
        for p in (0..levels).map(|k| FIRST_BLANK + k) {
        for these in stretches.chunk_by(|a, b| a.0 == b.0) {
        for var in dear.into_iter().filter(|&var| told.insert(var)) {
        found
        hint: Name,
        if !out.put_off.is_empty() {
        if !self.m.has_forgotten() {
        if (refused || some) && !self.m.has_forgotten() {
        if its == u32::MAX && !unread && self.told.room == 0 && self.told.roomy < 2 {
        if k.lets == Val::NONE || size(self.m, sizes, t) <= LONG {
        if let (Late::Result, Problem::Pair(part)) = (&self.site().late, problem)
        if let (Late::Says(say), Ok(Problem::Pair(_))) = (&site.late, what) {
        if made.stop.is_some() && self.told.refused_hovers.0 == self.told.hovers.len() {
        if matches!(self.tree[var].origin, Origin::Written | Origin::Given) {
        if open.is_empty() && self.told.holes.is_empty() {
        if self.guessing {
        if self.m.meter.spent() - self.told.began > SHOWN_IN_ALL && !self.mode.hovers {
        if self.matches.owed.is_empty() || !v.meta() {
        if self.nothing_open() {
        if self.tells() {
        if self.tells() {
        if self.wording {
        if self.wording {
        if took >= 10_000 && 100 * took >= now {
        its.map_or(ty, |it| it.0)
        k: values::Cx,
        let ((now, since, spent), done) = (&mut self.told.phases, self.m.meter.steps());
        let ([blanks, levels], mut in_part) = (self.m.blanks_made(), Set::default());
        let (all, outer) = (std::mem::take(&mut self.told.found), self.told.in_hand);
        let (before, ty) = (self.m.outer(k, level), self.type_as_stated(k, level));
        let (beneath, sides) = (None, self.sides(site.cx, what, false));
        let (depth, mut next) = (at.map_or(0, |k| out.depths[k as usize]), at);
        let (holes, hovers) = (self.holes.len(), self.hovers.len());
        let (k, pruned) = (self.m.row(b).cx, self.m.row(b).dead());
        let (k, row) = (self.origin(b).cx.k, self.m.row(b));
        let (mut all, mut known) = (Vec::<SolvedLate>::new(), Map::default());
        let (mut all, mut sum) = (Vec::<SolvedLate>::new(), 0);
        let (mut at, mut depth) = loop {
        let (mut bound, mut first, mut several) = (Vec::new(), Map::default(), Set::default());
        let (mut todo, mut row, mut k) = (Vec::new(), cx.last_row(), cx.k);
        let (mut told, mut all) = (Set::default(), std::mem::take(&mut self.told.guessed));
        let (one, other) = (self.show_level(a), self.show_level(b));
        let (origin, row) = (self.origin(b), self.m.row(b));
        let (stated, term) = (written.and_then(|it| it.0), written.map(|it| it.1));
        let (terms, head) = (self.m.terms, values::data::spine(self.m.terms, t).0);
        let (terms, mut todo) = (self.m.terms, vec![t]);
        let (terms, mut todo, mut seen, mut named) = (
        let (tree, looks, mut told) = (self.tree, self.looks, Set::default());
        let (tree, mut told) = (self.tree, Set::default());
        let (tree, Some(at)) = (self.tree, no.map(|it| it.at)) else {
        let (ty, value) = match written.is_some_and(|it| !a_part(self.m, it.1)) && !open(self) {
        let a_part = |m: &Machine, mut t| {
        let again = types
        let again = |&b: &BlankId| {
        let all = &mut self.told.own_work;
        let all = self.told.holes.iter().filter(|it| reached(&it.1));
        let all = spent.iter().sum::<u128>().max(1);
        let any = |el: &mut Self| {
        let apart = apart.then(|| self.m.meter.apart());
        let apart = self.mode.hovers && self.items.decided && self.m.meter.allowances() == 0;
        let asking = Vec::from_iter(refusals.map(|it| it.at).chain(holes.map(|it| it.1.place)));
        let at = self.tell_cx(out, cx);
        let blanks = (since.blanks..now.blanks)
        let blanks = if some { self.m.blanks_made()[0] } else { 0 };
        let called = |b: &BlankId| {
        let candidates = Vec::from_iter(self.candidate_levels(cx).take_while(|_| !todo.is_empty()));
        let computing = cx.zip(found).map(|(cx, it)| {
        let cx = again.map(|it| it.0).or(types.map(|it| it.0));
        let cx = self.with_values(self.origin(b).cx, it.cx);
        let dead = |&(l, v): &(u32, Val)| v == Val::DEAD || pruned.binary_search(&l).is_ok();
        let dead = |&l| self.m.entry_at(k, l) == Entry::Dead;
        let done = self.m.catch(|m| m.widen(narrowed, done));
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let each = found.chain(self.m.large_solutions().iter().map(of_a_blank));
        let each = |on| Unsolved { open: meta(on) };
        let ends = |mut t| {
        let exact = Set::from_iter(bound.iter().filter(spelled).map(|it| it.0));
        let found = self.told.written.iter().map(|it| (it.1, it.2, it.3, it.4));
        let found = types.zip(self.told.unfinished).and_then(|(it, first)| {
        let found = work(self);
        let from = el.told.shown.len();
        let goal = |it: &(Cx, _)| matches!(it.1, crate::hover::Noted::Goal(..));
        let goals = self.told.holes.iter().filter_map(|it| match it.1.is {
        let goals = Set::from_iter(goals);
        let holds = |call| {
        let holes = self.told.holes.iter().filter(|_| self.mode.hovers);
        let in_hand = self.told.in_hand.map(|e| self.tree.at(e));
        let is_let = matches!(self.m.entry_at(k, level), Entry::Let);
        let is_let = matches!(self.m.entry_at(k, level), Entry::Let);
        let it = self.m.own_term(b);
        let its = stated.filter(|it| self.m.is_made_from(k, it.1));
        let later = self.told.holes.split_off(met.min(self.holes_met()));
        let lets =
        let levels = (since.levels..now.levels).map(|k| FIRST_BLANK + k);
        let levels = levels.filter(|&p| self.m.level_is_open(p) && !of_a_hole(p));
        let levels = Vec::from_iter(levels.map(On::Level));
        let lost = k.depth..self.origin(b).cx.depth();
        let lost = lost.filter(|_| self.has_lost_its_last(b));
        let most = (0..6).max_by_key(|&k| shares[k]).expect("six");
        let mut above = vec![
        let mut all = self.told.guessed.clone();
        let mut all = std::mem::take(&mut self.told.own_work);
        let mut dear = Vec::new();
        let mut decided = self.has_waited_for();
        let mut its = match unread {
        let mut met = Vec::new();
        let mut named = Map::default();
        let mut one = |el: &mut Self, written: Option<Tm>, v, of| match written {
        let mut open = Vec::from_iter(blanks.clone().filter(owed).map(On::Blank).chain(levels));
        let mut out = Telling {
        let mut places = Map::<_, Vec<_>>::default();
        let mut shares = spent.map(|it| (it * u128::from(steps) / all) as u64);
        let mut stretches = Vec::from_iter(self.m.lacked().iter().map(whole));
        let mut told = Set::from_iter(all.map(|it| it.0));
        let named = Map::from_iter(named.filter_map(|it| Some((it.0?, (it.1, it.2, it.3)))));
        let named = self.told.written.iter();
        let named = |e| match tree[TmId::new(e)] {
        let names = |el: &mut Self, former, v, src: u32| {
        let narrowed = (self.m).narrow(SHOWN_STEPS.max(self.mode.asked.work).max(self.told.room));
        let none = made.unsolved.is_empty() && self.told.holes.is_empty();
        let now = self.m.meter.steps();
        let now = self.mark();
        let of_a_blank = |&(mut b, steps): &(BlankId, u64)| {
        let of_a_hole = |p| matches!(self.level_origin(p).1, LevelOrigin::UniverseOf(b) if self.is_open(BlankId(b.0)) && self.role(BlankId(b.0)) == Role::Hole);
        let of_patterns = |it: &mut Later| matches!(it, Later::Pattern(..));
        let of_patterns = |it: &mut Later| matches!(it, Later::Pattern(..));
        let open = |el: &mut Self| {
        let outer = self.phase(phase);
        let outward = |e| std::iter::successors(e, |e: &TmId| *above.get(e.ix())?);
        let owed = |b: &BlankId| matches!(self.role(*b), Role::Free | Role::Instance);
        let pair = Box::new(PairThatWaited { beneath, sides });
        let pairs = self.pairs_that_wait_on(b);
        let patterns = Vec::from_iter(self.told.later.extract_if(.., of_patterns));
        let put = |m: &mut Machine, gone: &Map<DefId, Tm>, t| {
        let reached = |it: &(TmId, Hole)| matches!(it.1.is, HoleIs::Goal { .. });
        let reached = |it: &Hole| matches!(it.is, HoleIs::Goal { .. });
        let reads = |m: &mut Machine| m.read(&Ren::own(before), ty).is_ok();
        let refusals = (made.stop.iter()).flat_map(|it| std::iter::once(it).chain(&it.also));
        let refused = made.stop.as_ref().is_some_and(|no| !no.is_declined());
        let row = |(of, _, row): (Option<_>, _, _)| OwnWork {
        let some = !(none && made.hovers.is_empty() && made.filled.is_empty());
        let some = self.group_holds(crate::text::UNFOLD);
        let some = some || !self.told.notes.is_empty() || self.guessing;
        let Some(body) = m.body_text(d, values::Held::NONE) else {
        let spelled =
        let spent = self.told.phases.2.map(u128::from);
        let stated = self.told.stated_so.get(&(level, ty));
        let stated = |el: &mut Self, v| {
        let t = self.unless_it_stops(|el| read(el.m));
        let t = self.unless_it_stops(|el| {
        let t = self.without_the_withdrawn(out, t);
        let term = made.map(|t| self.m.terms.sizes(t, (took / 16).min(1_000_000)));
        let theirs = match self.sketch {
        let these = (cx.depth() - n..cx.depth()).filter(|_| self.tells());
        let these = out.by_forms.clone();
        let these = Vec::from_iter(these);
        let through = |el: &mut Self| {
        let told = std::mem::take(&mut self.told);
        let took = now.saturating_sub(began);
        let trial = (self.mode.steps / 25).min(A_TRIAL);
        let ty = self.m.type_at(k, level);
        let types = self.told.comparing.filter(|it| it.2);
        let unread = self.m.entry_at(k, level) == Entry::Dead
        let used = std::cell::LazyCell::new(|| Set::from_iter((0..tree.tms()).filter_map(named)));
        let value = is_let.then(|| self.m.at_level(k.env, level));
        let values = (0..).zip(self.m.entries_from(k.env.list, 0));
        let whole = |&(mut b, since, until): &(BlankId, u64, u64)| {
        let whole = |&b: &BlankId| match self.origin(b).what {
        let whose = std::iter::successors(whose, whole).last();
        let whose = |b: BlankId| {
        let written = self.told.lets.get(&row).copied().filter(|_| is_let);
        let written = self.told.lets.get(&row).filter(|_| is_let && out.by_need);
        let written = |b: &BlankId| self.origin(*b).what == BlankOrigin::Written;
        level: u32,
        level: u32,
        levels: std::ops::Range<u32>,
        made.holes = self.told.holes.drain(..).map(|it| it.1).collect();
        made.holes = self.told.holes.iter().map(|it| it.1.clone()).collect();
        made.holes = self.told.holes.iter().map(|it| it.1.clone()).collect();
        made.notes = std::mem::take(&mut self.told.notes);
        made.notes.clone_from(&self.told.notes);
        made.notes.clone_from(&self.told.notes);
        made.told = out.told;
        made.told.bodies_read = told.bodies_read;
        made.told.determined = told.determined;
        make(el);
        Mark([holes, hovers, self.notes.len(), self.later.len()])
        match (all.iter_mut()).find(|it| (it.0, it.2.doing) == (whose, doing)) {
        match ahead != 0 && self.tells() && self.are_of_a_signature(ahead) {
        match done {
        match it {
        match m.node(m.terms.head_of(m.terms.lams(body).1)) {
        match m.view(ty) {
        match name != Name(0) && self.tells() {
        match on {
        match on {
        match out.gone.is_empty() {
        match self.unless_it_stops(find) {
        match site.late {
        match what {
        mut at: Context,
        On::Blank(b) => Meta::Blank(blank(b)),
        On::Level(p) => Meta::Level(p - FIRST_BLANK),
        open.into_iter().map(each).collect()
        open.retain(|&on| !self.born_before(since, on) && !theirs.iter().any(|it| it.0 == on));
        open.sort_by_key(|&on| self.place_of(on));
        origin.what == BlankOrigin::Written
        out.here = (at, 0);
        out.writer.finish(&mut made.shown);
        out.writer.shows = true;
        out.writer.term(self.m, t)
        out: &mut Telling,
        out: &mut Telling,
        out: &mut Telling,
        reason: Why,
        return !ty.waits();
        row.cx.depth == k.bound && row.dead().iter().all(dead)
        self.ask_dropped_that_is_closed()
        self.dropped.extend(self.holes.drain(holes..));
        self.dropped.len()
        self.dropped.truncate(keep);
        self.hovers.drain(hovers..).filter(goal).collect()
        self.hovers.truncate(hovers);
        self.late(Err([a, b]), Some(Box::new(Solvers::Levels { one, other })))
        self.late_at(self.site().clone(), what, reason)
        self.later.truncate(later);
        self.look_at_patterns();
        self.m.rewrite(t, &mut |m, part, under| {
        self.mode.hovers || self.tells_without_hovers()
        self.note_dead_text();
        self.notes.truncate(notes);
        self.phase(outer);
        self.phase(Phase::Terms);
        self.show_at(cx, v, Val::NONE)
        self.show_tm(cx, it.tm)
        self.showing(cx, Showing::Term(t))
        self.showing(cx, Showing::Value(v, ty, cx.depth()))
        self.showing(cx, Showing::Value(v, Val::NONE, top))
        self.stated_for_others();
        self.tell_unnamed(out, at, cx.k, depth..cx.depth())
        self.tell_value_at(out, k, v, Val::NONE)
        self.tell_what_was_put_off(made);
        self.told
        self.told.holes.extend(later.into_iter().filter(reached));
        self.told.holes.is_empty() && self.told.notes.is_empty() && self.told.later.is_empty()
        self.told.holes.iter().any(|it| it.0 == hole)
        self.told.holes.len()
        self.told.holes.push((e, hole));
        self.told.in_hand = outer;
        self.told.later.push(Later::InParts(Box::new(work)));
        self.told.later.push(Later::Work(Box::new(work)));
        self.told.levels.push(l);
        self.told.notes.append(&mut self.told.warnings);
        self.told.notes.append(&mut self.told.warnings);
        self.told.notes.push(Note { place, kind, of });
        self.told.of_holes = theirs.iter().map(|it| (meta(it.0), blank(it.1))).collect();
        self.told.shown.push((cx, it));
        self.unless_it_stops(any).unwrap_or(false)
        self.unless_it_stops(through).flatten().unwrap_or(v)
        self.unsolved_but(since, &[])
        self.unsolved_but(since, &theirs)
        self.wording || self.sketch || self.tree.calls() > 0
        shares
        shares[most] += steps - shares.iter().sum::<u64>();
        Shown(self.told.shown.len() as u32 - 1)
        ShownLevel(self.told.levels.len() as u32 - 1)
        site: Site,
        spent[*now as usize] += done.saturating_sub(std::mem::replace(since, done));
        std::mem::replace(now, next)
        Step::Bind {
        StoppedAt {
        stretches.sort_unstable();
        t.map_or(u32::MAX, |t| self.put_shown(out, t))
        t.map_or(u32::MAX, |t| self.put_shown(out, t))
        ty = m.open(ty);
        ty = m.peek(ty);
        use BlankOrigin::{Component, Field, Implicit, Pruned, Refined, Written};
        use BlankOrigin::{Component, Field, Implicit, Pruned, Refined, Written};
        use BlankOrigin::{Component, Field, Implicit, Pruned, Refined, Written};
        use BlankOrigin::{Component, Pruned, Refined};
        use BlankOrigin::{Component, Pruned, Refined};
        use BlankOrigin::{Field, Implicit, Written};
        use BlankOrigin::{StatedByCon, TypeOfBinder};
        value.inspect(|&v| self.m.list_parts(v));
        values.filter(dead).map(|it| it.0).chain(lost).collect()
        what: Result<Problem, [Level; 2]>,
        while let Some((t, under)) = todo.pop() {
        while let Some(k) = next.filter(|_| !named.is_empty()) {
        while let Some(t) = todo.pop() {
        while self.names.depth_at(row) > cx.depth() {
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
        })
        }));
        });
        });
        });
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
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[cold]
    #[inline]
    ) -> (u32, Option<u32>) {
    ) -> Context {
    ) -> Finding {
    ) -> Option<&mut Vec<(Shown, Shown, Option<Shown>)>> {
    ) -> Step<u32> {
    /// `before_the_argument`, if the places ahead are a signature's: those of a record's field are no arguments.
    /// `comparing` and `again` when it was made, if it had been put off
    /// `compiled`: by the compiler of matches.
    /// `ty`: the value's type, or `NONE`.
    /// `unsolved` at the end of a body, less what the filling of a hole past the blocks' headers may decide.
    /// `work` is done when the run has ended, unless a trial that asked for it is dropped.
    /// A case whose faces wait for a hole is shown as what it gives.
    /// A comparison that `waits` is shown as it was asked; one that has failed, if else a call of a call would be lost.
    /// A hole is out of reach only if no visit has come to it.
    /// a pattern has bound the variable at this type; whether it stands in a match, and whether seals are opened for its type
    /// A refusal of the kernel's that names the term stands there.
    /// A term that is long as a tree names the lets whose values name no variable, as it does the others.
    /// A value whose variables lie below `top`, perhaps beyond the context.
    /// A written blank that was pruned of its innermost variables still stands beneath their names.
    /// All that `make` shows is wanted.
    /// An entry is read in the values' context that stood before the next face.
    /// An omitted argument that was pruned into the solution of an omitted function is told as what is left of that.
    /// any run.
    /// Before the binder of the argument that the signature calls so.
    /// beside a hole: what a match has found that is open, with the type of its place
    /// blanks that are named or shown, and the terms that have been gone through for them
    /// By step: how many entries there are after it, and those that are put off.
    /// definitions that the group has made, each with its type and body; those that were withdrawn are shown so
    /// Fills in what the handles stand for.
    /// Finds the variables that are spelled like constructors.
    /// for a refusal at a limit: the innermost text that is being read, and the outermost comparison, with whether it is of types
    /// Forgets the holes that trials have dropped from `keep` on, and gives how many are left.
    /// Gives the one that was in progress.
    /// how many hovers stood before a reading whose recursion was refused, and that reading's
    /// how many types of entries were read so
    /// in a run that guesses: what was open at a guess
    /// in such a run, the comparisons that met a blank
    /// in such a run, where the run before it was refused
    /// it bounds each of its parts
    /// it took too long to find out
    /// its type and value
    /// Notes dead text first.
    /// notes on patterns, until their turn comes
    /// of `cx`.
    /// of a `let`, by its row: the terms of its type, if that is written, and of its value
    /// of a row of names over these types: its context
    /// Of a run that has guessed: the blanks that the text can write, each with what it took.
    /// of a stand-in that was given up, what it waited for
    /// of the terms that the writer is asked for
    /// Of what is open, what is written is named first, and a level last.
    /// Shares of `steps` that add up to it.
    /// solved blanks stay in it
    /// Something that is compared with the blank names another variable or definition at the former of `ty` than the head of `t`, a term
    /// Takes out what an editor is told since the mark, and gives the goals among it.
    /// The `let` that has just been bound is shown by these terms.
    /// The `let`s that a term names, which was read in this context.
    /// the argument whose type is being matched with its place's, and its call
    /// the arguments that are given by name, each with the number of its slot
    /// The blank has lost no entry of its context.
    /// The blank was pruned for the scope of another, or at two values of its own.
    /// The blank's solution, in the context in which the blank is written.
    /// The blanks and levels made since the mark that are open. A stand-in is listed only if nothing else is.
    /// The boundary of the goal for which this blank stands.
    /// the call whose result is being matched with the goal
    /// the comparison that had been put off and is being run again
    /// the context of what is being read, with the binders beyond it; and what has been read so
    /// the first comparison that was left to the kernel and took more than the words' room
    /// the first few of them
    /// The five longest waits that took a hundredth of `steps` or more. The parts of one blank count as one.
    /// The five pieces that took the most steps.
    /// The goal of the hole `e`.
    /// the handles that tactics' words hold
    /// the holes that trials met and dropped
    /// the implicit arguments of which it is being asked what determines them, and whose they are
    /// The kernel's word on what a run has guessed: each term has the type of its blank.
    /// The last `n` entries stand for the open places of a section.
    /// the note of the head that is applied next; how many readings of clauses have begun
    /// The number of the term's node; `u32::MAX` if it is too long to read.
    /// the patterns or clauses at which the run stands while no term is in hand
    /// the phase in progress, the work done when it began, and that of each phase so far
    /// the projections of the `open` line that was read last
    /// the row of the last field with implicit places that was projected
    /// the steps of the task of the call that a limit stopped
    /// The telling has stopped. Holes and notes stand without their terms.
    /// the text at whose check each blank was solved
    /// the type of a call whose rest waits, and for what
    /// the type that an entry had before a match gave it this one, which names nothing dead; and the context that ends in it
    /// the work that had been done when the telling began
    /// The written blanks and omitted arguments of the calls and lets around a refusal stand in its terms for their solutions.
    /// The written blanks that were solved by the constant of an `unfold … in`. No text shows that, so the `let` of one keeps it.
    /// was taken for, or as a part of it.
    /// What `find` gives, or nothing at `cx` if it stops.
    /// What `work` gives within what showing a term may take.
    /// What a constructor has left open of the type that it states, and the type of a term that waits, is told as what that type
    /// what a match has found and took long to write, or a blank stands for: that blank, what was left out, and the steps
    /// what a tactic was deciding when a limit stopped it
    /// what showing the term in hand may take, if that is more than usual
    /// What the match found in the call of which a later argument is refused is told as a blank that was solved there.
    /// What was left out under a `let` and took long to write: the ten largest, if all took a hundredth of these steps.
    /// where a comparison waits for what a tactic's choice may not decide
    /// Where no goal lists a context, a written `let` is read when something names it.
    /// Where the run stood when it was stopped.
    /// Whether what serves display alone is kept in this run. If not, a refusal is worded by another. A tactic's note can show terms in
    /// with its type or `NONE`, under so many variables, of which those past the context have no names
    /// With its type, which some values need to be read; `NONE` for a type.
    /// with the steps of the piece whose term is counted
    /// Work that began at so many steps has ended, and may have made this term.
    AsItIs(Tm),
    Blank(b.0)
    Blank, BlankOrigin, BlankTold, BoundaryMismatch, CannotInfer, Context, Held, Holds, Kind,
    by_forms: Set<u32>,
    by_need: bool,
    const TICKET: u32 = 1 << 31;
    depths: Vec<u32>,
    dropped: Vec<(TmId, Hole)>,
    false
    fn by_closed_lets(&mut self, sizes: &mut Map<Tm, u64>, k: values::Cx, t: Tm) -> Tm {
    fn dead_for(&self, b: BlankId) -> Vec<u32> {
    fn decided_near(&mut self, made: &Made, out: &mut Telling) {
    fn found_before(&mut self, no: Option<&Finding>) {
    fn has_lost_its_last(&self, b: BlankId) -> bool {
    fn is_as_it_was_made(&self, b: BlankId) -> bool {
    fn late(&mut self, what: Result<Problem, [Level; 2]>, reason: Why) -> Finding {
    fn left_of_a_family(&mut self) {
    fn node_of(&mut self, out: &mut Telling, read: impl FnOnce(&mut Machine) -> Tm) -> u32 {
    fn put_shown(&mut self, out: &mut Telling, t: Tm) -> u32 {
    fn show_solution(&mut self, b: BlankId) -> Shown {
    fn showing(&mut self, cx: Cx, it: Showing) -> Shown {
    fn sides(&mut self, cx: Cx, what: Result<Problem, [Level; 2]>, waits: bool) -> SidesThatWaited {
    fn solved_by_forms(&mut self, out: &mut Telling) {
    fn stated_for_others(&mut self) {
    fn tell_blanks(&mut self, out: &mut Telling) {
    fn tell_cx(&mut self, out: &mut Telling, cx: Cx) -> Context {
    fn tell_entry(
    fn tell_term(&mut self, out: &mut Telling, cx: Cx, it: Showing) -> (u32, Context, u32) {
    fn tell_the_lets_of(&mut self, out: &mut Telling, t: Tm, (at, more): (Context, u32)) {
    fn tell_unnamed(
    fn tell_value(&mut self, out: &mut Telling, k: values::Cx, v: Val) -> u32 {
    fn tell_value_at(&mut self, out: &mut Telling, k: values::Cx, v: Val, ty: Val) -> u32 {
    fn tell_what_was_put_off(&mut self, made: &mut Made) {
    fn terms_of_an_entry(
    fn through_cases(&mut self, cx: Cx, v: Val) -> Val {
    fn unsolved_but(&mut self, since: Since, theirs: &[(On, BlankId)]) -> Vec<Unsolved> {
    fn was_dear(&mut self, doing: Doing, whose: Option<BlankId>, took: u64, made: Option<Tm>) {
    fn what_would_fit(&mut self, out: &mut Telling) {
    fn without_the_withdrawn(&mut self, out: &mut Telling, t: Tm) -> Tm {
    for _ in 0..8 {
    gone: Map<DefId, Tm>,
    here: (Context, u32),
    holes: Vec<(TmId, Hole)>,
    InParts(Box<dyn FnOnce(&mut El<'_, '_>, &mut Made)>),
    later: Vec<Later>,
    let ty = m.open(ty);
    let ty = m.peek(ty);
    let View::Call(mut d, ..) = m.view(ty) else {
    lets: Map<u32, (Option<Tm>, Tm)>,
    LevelOrigin, Mark as Marked, Matter, Meta, Shown, ShownLevel, Step, Stopped as StoppedAt, Sym,
    levels: Vec<Level>,
    loop {
    match (first.start >= TICKET, last.start >= TICKET) {
    match on {
    met: Vec<u32>,
    notes: Vec<Note>,
    Nothing,
    of_calls: Vec<std::ops::Range<usize>>,
    of_holes: Vec<(Meta, Blank)>,
    own_work: Vec<(Option<BlankId>, u64, OwnWork)>,
    Pattern(Var, Val, [bool; 2]),
    phases: (Phase, u64, [u64; 6]),
    pub again: Option<(Cx, Place)>,
    pub ahead: Vec<(TmId, Vec<Option<Thing>>)>,
    pub all_dear: Vec<(Cx, Place, bool, [Val; 2])>,
    pub around_the_dear: Option<((Cx, Place, bool, [Val; 2]), (Cx, Place))>,
    pub at: Place,
    pub began: u64,
    pub bodies_read: Vec<u32>,
    pub by: Place,
    pub call: TmId,
    pub chosen_at: Set<Place>,
    pub compared: Vec<(crate::unify::Pair, crate::wait::Site)>,
    pub comparing: Option<(Cx, Place, bool, [Val; 2])>,
    pub copies: u32,
    pub cx: Cx,
    pub dear: Option<(Cx, Place, bool, [Val; 2])>,
    pub determined: Vec<(DeclId, Vec<Option<antt_tree::rows::How>>)>,
    pub doing: Option<u32>,
    pub examined: Option<(Thing, Vec<Name>)>,
    pub field: Option<antt_tree::Item>,
    pub fields_opened: Vec<Tm>,
    pub fn a_hole(&mut self, e: TmId, hole: Hole) {
    pub fn a_pattern_binds(&mut self, var: Var, ty: Val, [in_a_match, compiled]: [bool; 2]) {
    pub fn as_written(&mut self, inner: Cx, ty: Option<Tm>, value: Tm) {
    pub fn back_to(&mut self, Mark([holes, hovers, notes, later]): Mark) {
    pub fn before_the_argument(&mut self, cx: Cx, name: Name) -> Cx {
    pub fn before_the_place(&mut self, cx: Cx, ahead: u32, name: Name) -> Cx {
    pub fn did(&mut self, doing: Doing, whose: Option<BlankId>, began: u64, made: Option<Tm>) {
    pub fn for_a_call(el: &mut El, make: impl FnOnce(&mut El)) {
    pub fn goals_boundary(
    pub fn goals_since(&mut self, Mark([_, hovers, ..]): Mark) -> Vec<(Cx, crate::hover::Noted)> {
    pub fn has_open_places(&mut self, cx: Cx, n: u32) -> Cx {
    pub fn holes_met(&self) -> usize {
    pub fn in_phase<T>(&mut self, phase: Phase, work: impl FnOnce(&mut Self) -> T) -> T {
    pub fn keep_dropped(&mut self, keep: usize) -> usize {
    pub fn mark(&self) -> Mark {
    pub fn note(&mut self, place: Place, kind: NoteKind, of: Vec<Thing>) {
    pub fn note_narrowed(&mut self, b: BlankId, on_behalf: Option<BlankId>) {
    pub fn note_served(&mut self, cx: Cx, served: Tm, call: Tm) {
    pub fn nothing_is_told(&mut self) -> bool {
    pub fn one_word_of_each_hole(&mut self) {
    pub fn only_goals_since(&mut self, met: usize) {
    pub fn phase(&mut self, next: Phase) -> Phase {
    pub fn phases(&mut self, steps: u64) -> [u64; 6] {
    pub fn place_of(&self, on: On) -> Place {
    pub fn rank_in_words(&self, on: On) -> u8 {
    pub fn show(&mut self, cx: Cx, v: Val) -> Shown {
    pub fn show_at(&mut self, cx: Cx, v: Val, ty: Val) -> Shown {
    pub fn show_below(&mut self, cx: Cx, v: Val, top: u32) -> Shown {
    pub fn show_found(&mut self, cx: Cx, find: impl FnOnce(&mut Self) -> (Cx, Tm)) -> Shown {
    pub fn show_level(&mut self, l: Level) -> ShownLevel {
    pub fn show_tm(&mut self, cx: Cx, t: Tm) -> Shown {
    pub fn stands_at(&mut self, t: Tm, at: Place) {
    pub fn tell_later(&mut self, work: impl FnOnce(&mut El<'_, '_>, &mut Made) + 'static) {
    pub fn tell_later_in_parts(&mut self, work: impl FnOnce(&mut El<'_, '_>, &mut Made) + 'static) {
    pub fn tells(&self) -> bool {
    pub fn tells_without_hovers(&self) -> bool {
    pub fn type_as_stated(&self, k: values::Cx, level: u32) -> Val {
    pub fn unless_it_stops<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub fn unsolved(&mut self, since: Since) -> Vec<Unsolved> {
    pub fn unsolved_in_a_body(&mut self, since: Since, own_text: Since) -> Vec<Unsolved> {
    pub fn was_met(&self, hole: TmId) -> bool {
    pub found: Vec<FoundByAMatch>,
    pub found_at: Vec<[Val; 2]>,
    pub given_by_name: Vec<(usize, crate::skeleton::Implicit, TmId)>,
    pub guessed: Vec<BlankId>,
    pub head: Option<u32>,
    pub hovers: Vec<(Cx, crate::hover::Noted)>,
    pub in_hand: Option<TmId>,
    pub is: [Val; 2],
    pub level_lists: Vec<(Place, Vec<Level>)>,
    pub looked_up: Vec<(Shown, Place, [Thing; 2])>,
    pub made: Vec<(DefId, [Tm; 2])>,
    pub matched: Option<(Place, TmId)>,
    pub met: Option<Place>,
    pub more_are_dear: bool,
    pub narrowed: Vec<(Blank, Option<Blank>)>,
    pub places: Vec<Place>,
    pub refined_levels: Vec<(u32, Blank)>,
    pub refused_at: Option<Place>,
    pub refused_hovers: (usize, Vec<(Cx, crate::hover::Noted)>),
    pub solved_at: Map<u32, Place>,
    pub stands_at: Option<Place>,
    pub stated_so: Map<(u32, Val), (Val, values::Cx)>,
    pub steps_of_the_call: u64,
    pub types_that_wait: Vec<(BlankId, BlankId)>,
    pub unfinished: Option<Unfinished>,
    pub unnamed: Vec<Vec<u32>>,
    pub waited_for: Map<u32, On>,
    pub what: BlankOrigin,
    pub withdrawn: Vec<(DefId, [Tm; 2])>,
    pub written: Vec<(Option<u32>, Cx, Place, BlankOrigin, u64)>,
    pub(crate) fn another_is_spoken_of(&mut self, b: BlankId, cx: Cx, t: Tm, ty: Val) -> bool {
    pub(crate) fn failed_late(&mut self, problem: Problem, why: Why) -> Finding {
    pub(crate) fn guesses_are_typed(&mut self) -> Res {
    pub(crate) fn large_solutions(&self, steps: u64) -> Vec<SolvedLate> {
    pub(crate) fn late_at(
    pub(crate) fn leave_untold(&mut self, made: &mut Made, met: Option<antt_tree::finding::Limit>) {
    pub(crate) fn levels_failed_late(&mut self, a: Level, b: Level) -> Finding {
    pub(crate) fn look_at_patterns(&mut self) {
    pub(crate) fn own_work(&mut self) -> Vec<OwnWork> {
    pub(crate) fn solved_late(&self, steps: u64) -> Vec<SolvedLate> {
    pub(crate) fn stopped(&mut self, steps: u64) -> StoppedAt {
    pub(crate) fn tell(&mut self, made: &mut Made) {
    put_off: Map<u32, (values::Cx, u32)>,
    read: Vec<(Tm, (Context, u32))>,
    room: u64,
    roomy: u8,
    rows: Map<(u32, Val), Context>,
    seen: Set<Tm>,
    self as values, At, BlankId, DefId, Entry, FIRST_BLANK, Level, Machine, Map, Name, Node, Ren,
    served: Vec<[Shown; 2]>,
    Set, Stopped, Tm, Unfinished, Val, View, Writer,
    shown: Vec<(Cx, Showing)>,
    sizes: Map<Tm, u64>,
    Sym(name.0)
    Term(Tm),
    Thing, TypeMismatch, Unsolved, Waiting, Why,
    told: antt_tree::finding::Told<u32, antt_tree::ids::Level>,
    Value(Val, Val, u32),
    warnings: Vec<Note>,
    Work(Box<dyn FnOnce(&mut El<'_, '_>, &mut Made)>),
    writer: Writer,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! ends.
//! What a group tells: the terms that findings show, goals, hovers, notes, and what is left open. Nothing is read back before the group
/// A name of the kernel's, as a finding names it.
/// An omitted argument that the type of a written one has told.
/// And all of a group's.
/// From the first place to the end of the last. A host's ticket has no extent: beside it stands the range, and of two the first.
/// The head form of a type, as far as no seal is opened.
/// The steps after which two calls are shown at a stop, at most.
/// The steps that reading one term back may take.
/// The work that the head form of a pattern variable's type may take: some 3,000 steps.
/// Whether a type shows its former with nothing computed: as it stands, or at the head of a few bodies.
/// Work for what is told alone. It is done when the run has ended, so that it spends none of the run's steps.
const A_FEW_TYPES: usize = 64;
const A_TRIAL: u64 = 1_000_000;
const HEAD_WORK: u64 = 1 << 14;
const LONG: u64 = 4096;
const SHOWN_STEPS: u64 = 1 << 16;
enum Later {
enum Showing {
fn short_of_a_seal(m: &mut Machine, mut ty: Val) -> Val {
fn shows_its_former(m: &mut Machine, ty: Val) -> bool {
impl El<'_, '_> {
impl Told {
pub fn blank(b: BlankId) -> Blank {
pub fn meta(on: On) -> Meta {
pub fn sym(name: Name) -> Sym {
pub fn up_to(first: Place, last: Place) -> Place {
pub struct FoundByAMatch {
pub struct Mark([usize; 4]);
pub struct Told {
pub(crate) const SHOWN_IN_ALL: u64 = 1 << 26;
struct Telling {
use antt_tree::finding::parts::{PairThatWaited, SidesThatWaited, Solvers};
use antt_tree::finding::{
use antt_tree::ids::Sort;
use antt_tree::made::{Doing, OwnWork};
use antt_tree::made::{Hole, HoleIs, Hover, Made, Note, NoteKind, OfACall, Phase, SolvedLate};
use antt_tree::syntax::{DeclId, Origin, Pat, Tm as Text, TmId, Var};
use antt_tree::{Finding, Place};
use antt_values::{
use crate::rules::of_a_term;
use crate::unify::{self, Problem};
use crate::wait::{Late, Mark as Since, On, Role, Site};
use crate::{Cx, El, Named, Res, cx};
}
}
}
}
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
