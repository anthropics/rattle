













































                            UNDER_FACE
                            word(Blocked::NonLinear)
                        return Err(if to < own.depth {
                        } else {
                        });
                    .all(|it| *it.0 == it.1)
                    .iter()
                    .zip(path_of(c, y))
                    Blocked::NotAPattern
                    Blocked::NotInvertible
                    c.note(conv::On::Blank(b));
                    c.send(&mut ren, x, to)
                    if x.tag() != Tag::Var {
                    let subject = told::blank(spine.id);
                    lower(c, &mut ren, own, l);
                    places.extend([first, to]);
                    repeated.push(l);
                    return Some(refuse(c, Solvers::OffItsBoundary { subject }));
                    Some(l)
                    }
                && !terms.mentions(f, 0, k) =>
                (0..n).for_each(|_| cx = m.assume(cx, Val::INTERVAL).0);
                (class != Entry::Proof).then_some(())?;
                (cx, x) = m.assume(cx, dom);
                (Err(met), &[i]) if met.is_empty() => return Some(Err(i)),
                (Err(met), _) if met.is_empty() => return None,
                (m.boundary(ty, dims).to_vec(), m.family(ty, dims))
                (stands, _) => *again = stands.is_err(),
                (ty, args) = (m.family(ty, dims), args.checked_sub(n as usize)?);
                (ty, args) = (m.pi_cod(ty, x), args - 1);
                (ty, v, depth) = (m.family(ty, run), m.ext_at(v, &dims), depth + n);
                (ty, v, depth) = (m.pi_cod(ty, x), m.app(v, x), depth + 1);
                (Vec::new(), end.unwrap_or(Val::NONE))
                // (where the blank's context has a let, another context has this variable)
                _ => c.out().lam(x, Binder::Term, term),
                _ if path => c.out().named(Node::ExtLam(term), &[x]),
                Answer::Differs => {
                Answer::Holds => {}
                Answer::Waits => waiting = true,
                c.note(conv::On::Blank(b));
                c.note(conv::On::Blank(g));
                c.note(conv::On::Blank(on));
                continue;
                depth += n;
                dom = m.pi_dom(ty);
                Err(_) => return opened(c, j, spine, inverse, other, again),
                Err(stop) if gets_its_place(c, inverse, stop) => {}
                family,
                has,
                if l < ren.prefix && !binds(c.entry_at(own, l)) {
                if let Some(b) = c.blocker(x) {
                if let Some(first) = first {
                let (class, x) = m.variable(depth, dom);
                let (class, x) = m.variable(depth, dom);
                let (dom, x);
                let dims = m.new_dims(depth, ty);
                let dims = m.run_of(&dims);
                let dims = Vec::from_iter((cx.depth..cx.depth + n).map(Val::dim));
                let dims = Vec::from_iter((depth..depth + n).map(Val::dim));
                let dom = m.pi_dom(ty);
                let dom = m.pi_dom(ty);
                let end = (class != Entry::Proof).then(|| m.pi_cod(ty, x));
                let first = if l < ren.prefix {
                let proof = matches!(view, View::Star);
                let run = m.run_of(&dims);
                let ty = c.type_of(x);
                named_on_its_faces(c, b)
                Ok(t) => return Ok(t),
                path_of(c, x)
                ren.fields.push((x, to));
                return Err(word(if proof {
                return Ok(None);
                return waits(Blocked::Occurs);
                return waits(Blocked::TermWaits);
                subject,
                terms.push((x, c.var(l as usize, ty)));
                Vec::new()
                View::CofVar(_) => c.out().lam(x, Binder::Cof, term),
                View::Dim(_) => c.out().lam(x, Binder::Dim, term),
                wants,
                }
                }
                }
                }
                } else {
                } else {
                }));
                };
            && c.first_in_term(t).is_none()
            && m.offends(&ren, m.type_at(cx, l), cx.depth)
            && named(m, &mut ren, l)?
            (other, term, guards) = (Val::NONE, t, c.guards_met());
            .find(|&b| c.host.role(b) == Role::Hole)
            .flatten()
            .from(1)
            .into_iter()
            .iter()
            .map(move |x| (x, m.kind(f) == Kind::ExtApp))
            .map(|theirs| c.premise(j.cx, Val::NONE, ty, theirs))
            .park(Problem::Sort(id), &[On::Blank(on)], Blocked::TypeNotKnown);
            .some()
            // (what is being run may let it through before anything has to be opened)
            [p, q].map(|v| as_an_entry(c, v, Stage::Horizon)),
            _ => break,
            _ => false,
            _ => None,
            _ => return None,
            _ => return None,
            _ => {
            _ => {}
            _ => {}
            _ if c.moves() != before => return Tried::Said(Said::Again(j.met[0], j.met[1])),
            _ if entry != Entry::Var => return Err(UNDER_FACE),
            _ if p == q => {}
            Answer::Differs => return Ok(Tried::Said(Said::Is(false))),
            Answer::Holds => {}
            Answer::Waits => waiting = true,
            as_an_entry(c, f, stage)
            c.entry_at(own, l),
            c.hold(antt_values::hold::Held::Solved(depth, [flex, now, at]));
            c.note(conv::On::Blank(hole));
            Compared::Waits
            continue;
            continue;
            el.m.every_open(el.m.at_level(cx.env, level), &mut seen.1, &mut open);
            el.park(Problem::Sort(id), &[On::Blank(on)], Blocked::TypeNotKnown);
            Entry::Dim | Entry::Cof if p != q => return false,
            Entry::Var if c.aux(p) != c.aux(q) => apart.push(l),
            Entry::Var if c.binder_of(p) != c.binder_of(q) => return false,
            Entry::Var if p.tag() != Tag::Var || q.tag() != Tag::Var => return false,
            Err(tried) => return tried,
            Err(why) => return refuse(c, why),
            false => c.note(conv::On::Blank(n)),
            false => c.note(conv::On::Blank(n)),
            i != k && projected(c, y) == Some(p) && alike()
            if (args.iter().map(|&a| terms.var(a))).eq((0..k).rev().map(Some))
            if c.is_introduction(j.a) || c.is_introduction(j.b) =>
            if let Some(on) = c.blocker(ext) {
            if named.contains(&id) {
            is.then(|| seen = Default::default()).is_some()
            let [ty, a, b] = [ty, spine.applied(), other].map(|v| c.subst(v, s));
            let [wants, has] = [l, m].map(|l| el.show_level(l));
            let alike = || {
            let arg = c.force(arg);
            let Compared::Differs(_) = el.levels_equal(l, m) else {
            let f = c.eval_with(c.scope_of(v), &vec![Val::STAR; k as usize], f);
            let gone = ren.fields.extract_if(.., |f| f.1 >= own.depth);
            let is = in_the_way(c.host, g, id, &mut seen);
            let level = el.m.count(lets) - 1;
            let named = if seen.insert(b) {
            let opened = (j.cx.late || !under_way).then(|| opening(c, j, ren, [now, ty]));
            let ren = &mut inverse.ren;
            let Some(Ok(t)) = opened.flatten() else {
            let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
            let under_way = guards.iter().any(|&g| c.host.waits_for(g).is_none());
            lets = el.m.outer(cx, level).all_lets();
            levels.insert(at, l);
            match (c.stand(j.cx, ty, end, other), &dims[..]) {
            match c.premise(j.cx, ty, a, b) {
            match c.read(&inverse.ren, other) {
            None => {
            None if fields.iter().enumerate().any(meets) => places.push(to),
            Ok(on) => owed = on,
            Ok(t) => (Val::NONE, t),
            Ok(Tried::Said(said)) => Some(said),
            ren.bars.as_mut().expect("bars").append(&mut guards);
            repeated.extend(gone.filter_map(|f| projected(c, f.0)));
            return Err(Solvers::Universe {
            return Err(waits(Blocked::Hole));
            return Err(word(Blocked::NonLinear));
            return false;
            return false;
            return said(Said::GoesOn);
            return Some(Ok(t));
            return Some(waits(Blocked::TypeNotKnown));
            Some(Answer::Differs) => return Tried::Said(Said::Is(false)),
            Some(Answer::Waits) => return waits(Blocked::TypeNotKnown),
            Some(first) => places.extend([first, to]),
            term = match c.view(arg) {
            todo.extend(named);
            Tried::Said(Said::Eta)
            Tried::Said(Said::GoesOn)
            true => c.host.note_narrowed(n, Some(id)),
            true => c.host.note_narrowed(n, Some(id)),
            unreachable!()
            view => {
            View::Blank(id, _) => c.host.role(id) == Role::StandIn && c.host.narrow(id),
            View::CofVar(i) => atoms.push((i, Val::cof_var(l))),
            View::Dim(i) => atoms.push((i, Val::dim(l))),
            View::Ext(n, ..) => {
            View::Ext(n, ..) => {
            View::Ext(n, ..) => {
            View::Pi(..) => {
            View::Pi(..) => {
            View::Pi(..) => {
            View::Proj(..) if projected(c, x).is_some() => ren.fields.push((x, to)),
            View::Sub(base, _, partial) => (vec![partial], base),
            View::Type(l) => return Some((depth, v, l)),
            View::Var(l) | View::Dim(l) | View::CofVar(l) => {
            without(m, &mut ren, cx, &[l]);
            }
            }
            }
            }
            }
            }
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
            };
            };
            };
            };
            };
        && hangs_on(c, j, other, &found.doubtful)
        && inverse.ren.fields.is_empty()
        && inverse.repeated.is_empty()
        && let Some((depth, v, l)) = at_its_end(c, depth, ty, now)
        (_, View::CofSort) => Sortless::Cofibrations,
        (_, View::Interval) => Sortless::Interval,
        (_, View::ProofSort(_)) => Sortless::Proofs,
        (at.list, prefix, Some(spine.id), Some(Vec::new()));
        (depth, ty) = (depth + 1, next);
        (inverse.places, inverse.ren.stamp) = (others, c.stamp());
        (inverse.ren.opens, inverse.ren.opens_all) = (false, false);
        (last || !named).then_some(named)
        (ren.opens, ren.opens_all, ren.stamp) = (last, last, m.stamp());
        (ren.way, ren.stamp) = (Way::Normal, c.stamp());
        (sides.into_iter()).for_each(|it| m.every_open(it, &mut Default::default(), &mut open));
        (Sort::Kan(m), _) => {
        (Sort::Open(on), _) => return Ok(on),
        );
        *el.m.openings() = u32::MAX;
        *m.openings() = u32::MAX;
        .any(|v| match c.view(v) {
        .bound_from(m.outer(own, ren.prefix.min(own.depth)), to)
        .collect()
        .collect::<Vec<_>>()
        .entries_from(x, from)
        .filter(|&&f| c.kind(f) == Kind::ExtApp)
        .filter(|_| !dims.is_empty())
        .find_map(|v| Some((v, c.read_at(&inverse.ren, v, ty, depth).ok()?)));
        .flat_map(each)
        .into_iter()
        .into_iter()
        .into_iter()
        .into_iter()
        .into_iter();
        .is_ok_and(|it| it.repeated.is_empty() && it.ren.fields.is_empty())
        .iter()
        .iter()
        .zip(c.entries_from(y, from));
        // (beside an argument that is passed over, so is each that is a field)
        // (what was found out of the way stays so)
        _ => None,
        _ => Sortless::Pretype,
        _ => v,
        _ if c.moves() != before => Ok(Tried::Said(Said::Again(j.met[0], j.met[1]))),
        all.push(label);
        answer => Some(Said::Is(answer == Answer::Holds)),
        Answer::Waits => None,
        c.a_few_steps(x)
        c.audit_opened("a solved pair", depth, at, |_| [flex, now], &text);
        c.every_open(other, &mut Default::default(), &mut open);
        c.every_open(ty, &mut Default::default(), &mut open);
        c.force(x)
        c.host
        c.host.did(Doing::Universe, Some(id), began, None);
        c.host.note_narrowed(id, None);
        c.open_blanks_of(term, &mut todo);
        c.send(&mut inverse.ren, x, to);
        c.solve(id, other, Some(At { tm: term, cx: own }));
        c.solve_by(id, At { tm: term, cx: own });
        el.m.open_blanks_of(t, &mut named);
        el.m.open_blanks_of(term, &mut named);
        el.m.retype(id, At { tm: read, cx });
        el.m.retype(id, At { tm: read, cx });
        Err(_) if !free => return waits(Blocked::StuckElimination),
        Err(sub) => sub,
        Err(why) => Compared::Differs(Some(Box::new(why))),
        Err(why) => return one_element(c, j, spine).unwrap_or(Tried::Waits(why)),
        false => (c.moves() != before).then_some(Tried::Said(Said::Again(j.met[0], j.met[1]))),
        false => Err(sub),
        family,
        field = below;
        for (arg, path) in arguments(c, spine).into_iter().rev() {
        for s in c.clauses(faces) {
        found,
        guards.retain(|&g| {
        if !binds(entry) {
        if binds || c.blocker(head) == Some(id) {
        if c.kind_of(ext) != Some(Kind::Ext) {
        if flex != c.row(id).own_value() {
        if let Ok(t) = c.read(&ren, end)
        if let Some(&g) = guards.first() {
        if let Some(hole) = open
        if m.entry_at(cx, l) == Entry::Var
        if places.iter().any(|&to| to >= own.depth) && stage < Stage::Last {
        if places.iter().any(|&to| to >= own.depth) {
        inverse.repeated.retain(|&it| it != l);
        let (at, text) = (c.type_of_pair(j).unwrap_or(Val::NONE), [term]);
        let (cx, mut open) = (el.m.row(g).cx, Vec::new());
        let (entry, [p, q]) = (
        let (mut todo, mut seen) = (Vec::new(), Set::default());
        let (path, dims) = (c.part(frame, 0), c.parts(frame).from(1));
        let (sides, next) = match m.view(ty) {
        let (theirs, before) = (c.type_of(now), c.moves());
        let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = c.view(x) else {
        let [base, partial, other] = [base, partial, other].map(|v| c.subst(v, s));
        let began = c.meter.steps();
        let binds = head.tag() == Tag::Lam || c.kind_of(head) == Some(Kind::ExtLam);
        let end = c.subst(other, s);
        let Err(at) = levels.binary_search(&l) else {
        let ext = c.force(ext);
        let ext = c.type_of(path);
        let faces = c.boundary(ext, dims);
        let faces = c.cof_any(faces.iter().step_by(2));
        let head = c.force(other);
        let lies = lies_in(c.host, id, depth, v, l);
        let meets = |(i, &(y, _)): (usize, &(Val, u32))| {
        let mut lets = cx.all_lets();
        let mut map = Vec::from_iter(dims.iter().map(|&i| (i, end)));
        let mut open = Vec::new();
        let mut seen = Default::default();
        let named = m.read(ren, m.type_at(cx, l)).is_err();
        let Ok(read) = el.m.read(&ren, ty) else {
        let p = projected(c, x).expect("a field");
        let s = c.substitution(&mut map, Default::default());
        let seen = |_: &u32| p >= ren.prefix || binds(c.entry_at(own, p));
        let Some(read) = opened(el.m, &mut ren, ty) else {
        let stated = c.app(partial, Val::STAR);
        let term = el.m.without_lets(el.origin(g).cx.k, term);
        let x = as_an_entry(c, x, stage);
        let x = c.name("x");
        loop {
        m.parts(f)
        m.read(ren, v).ok()
        m.read_at(ren, v, ty, ren.src)
        match c.premise(j.cx, base, other, stated) {
        match c.view(x) {
        match c.view(x) {
        match entry {
        match lies {
        match m.view(ty) {
        match m.view(ty) {
        match prune(c.host, n, levels) {
        match prune_from(c.host, n, level) {
        match ren.level(p).filter(seen) {
        match theirs
        named.extend(open.into_iter().flatten());
        None => match opened(c, j, spine, &mut inverse, now, &mut again) {
        None => return Err(waits(Blocked::Scope)),
        None => {}
        Ok(it) => it,
        Ok(None) => Compared::Held,
        Ok(Some(on)) => {
        Ok(tried) => return tried,
        On::Blank(b) => Some(b).filter(|&b| el.is_open(b)),
        On::Level(_) => None,
        places,
        places.dedup();
        places.sort_unstable();
        record::give_unit(c.host, spine.id);
        ren,
        repeated,
        repeated.push(p);
        resting.extend(named.then_some(l));
        resting: (Vec::new(), own),
        return Compared::Held;
        return Err(tried);
        return Err(Tried::Refused(out_of_scope(l)));
        return Err(waits(Blocked::Scope));
        return Err(waits(found.why));
        return Err(waits(found.why));
        return Err(word(Blocked::UnfoldedSince));
        return false;
        return false;
        return false;
        return false;
        return found.map_err(|l| Tried::Refused(out_of_scope(l)));
        return g == id;
        return Ok(waits(Blocked::TypeNotKnown));
        return said(Said::Again(j.met[0], j.met[1]));
        return said(Said::Again(j.met[0], j.met[1]));
        return said(Said::Again(j.met[0], j.met[1]));
        return said(Said::Eta);
        return subs.into_iter().find_map(|it| match it {
        return Tried::Said(Said::Again(spine.applied(), now));
        return tried;
        return true;
        return true;
        return true;
        return waits(Blocked::PruningTypeIllFormed);
        Said::Again(j.a, j.b)
        Said::Is(true)
        self.repeated.contains(&l) && self.resting.0.iter().all(|it| it.0 != l)
        self.repeated.contains(&l) || (self.ren.fields.iter()).any(|f| projected(m, f.0) == Some(l))
        Some((f, args))
        Some((v, t)) => (v, t),
        Some(Err(stop)) => stop,
        Some(None) => return Err(Tried::Refused(Solvers::Occurs { subject })),
        Some(Ok(t)) => return Ok(t),
        Some(Some(l)) => return Err(Tried::Refused(out_of_scope(l))),
        subject,
        term = c.shortened(term);
        tried => tried,
        Tried::Refused(Solvers::Occurs { .. })
        Tried::Refused(Solvers::Occurs { .. }) if j.a.waits() || j.b.waits() => {
        Tried::Said(Said::Is(true))
        true
        true => Ok(waits(Blocked::StuckElimination)),
        true => Some(waits(Blocked::TypeNotKnown)),
        ty = m.force(ty);
        ty = m.force(ty);
        ty = m.force(ty);
        v = below;
        View::Var(l) => Some(l),
        while let Some(b) = todo.pop() {
        while lets != Val::NONE && seen.1.insert(lets.0) {
        without(c, &mut ren, own, &places);
        {
        {
        {
        {
        {
        {
        |it| !it.repeated.is_empty(),
        |why| why == word(Blocked::NonLinear),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        });
        });
        },
        };
        };
        };
        };
        };
        };
    !m.by_spelling(|m| m.conv_ty(cx.depth as usize + by.len(), ty, copy))
    !rests_on(c, cx, ty, &others) && {
    (c.host).did(Doing::ReadingBack, Some(spine.id), began, found);
    (c.is_read(j.cx.depth, ty) == conv::Reads::One).then(|| {
    (c.read(&ren, ty).is_ok() || last && !rests_on(c, cx, ty, &inverse.places)).then_some(())?;
    (inverse.repeated).extend(inverse.resting.0.iter().map(|it| it.0));
    (ren.env, ren.prefix, ren.occurs, ren.bars) =
    (ren.opens, ren.opens_all, ren.stamp) = (true, true, c.stamp());
    (ren.opens, ren.opens_all, ren.way, ren.stamp) = (true, true, Way::Scan, c.stamp());
    (ren.prefix, ren.opens, ren.opens_all, ren.stamp) = (level, last, last, el.m.stamp());
    (ren.src, ren.dst, ren.stamp) = (depth, own.depth + applied.len() as u32, c.stamp());
    (ren.way, ren.notes, ren.stamp) = (Way::Scan, true, c.stamp());
    )
    *c.openings() = u32::MAX;
    *c.openings() = u32::MAX;
    *made = Some(term);
    // (applied to a field, it takes a value only as that is written)
    // (beside a hole the text is a sketch, and is told of this when the hole is filled)
    // (or have found at the end of a path a blank that the value does not name)
    // (past the depth in hand what is shared is lets and proofs, and the reading binds its own variables)
    // (the reading may have computed away what the value still holds: a variable, or a solution that names the blank)
    // (what is read later may let the term through)
    // (where faces may come to hold, a blank is what its type says there)
    // a field has a place if neither its variable nor a field above or below it stands beside it
    /// the places at which they stand
    /// The variable has no place of its own, but it or a field of it stands in the spine.
    /// The variable is repeated, and gets no place back.
    /// variables in hand that have no place of their own
    /// variables that have lost their places for what their types name, with these places, in this context
    again: &mut bool,
    again: &mut bool,
    all
    all.reverse();
    At, Binder, BlankId, Cx, Entry, Kind, Level, Machine, Name, Node, Ren, Stop, Tag, Tm, Val,
    both: [Val; 2],
    c.dimensions_met();
    c.forget_renamings();
    c.guards_met();
    c.host.unifier.why = Some(Box::new(why));
    c.meter.probe();
    c.meter.probe();
    c.stand(j.cx, Val::NONE, sub, other).ok()?;
    c.was_written(id, since);
    c.within(if j.cx.late { u64::MAX } else { super::A_LOOK }, |m| {
    c.within(work, |m| Conv::new(m).stand(j.cx, ty, v, copy)) == Some(Err(Vec::new()))
    c: &mut C,
    c: &mut C,
    c: &mut C,
    cx: Cx,
    depth: u32,
    dims
    dims.dedup();
    dims.retain(|_| alone);
    dims.sort_unstable();
    el.did(Doing::Cutting, Some(id), began, None);
    el.m.deeper();
    el.m.prune(id, &levels);
    el.m.prune_from(id, level);
    el: &mut El,
    Err(Solvers::NoUniverse {
    Err(waits(found.why))
    for &(n, level) in &found.prune_from {
    for &frame in spine.frames[..spine.applied]
    for (&x, l) in variables.iter().zip(j.cx.depth..) {
    for ((p, q), l) in both.zip(from..own.depth) {
    for ((to, x), entry) in all.zip(entries.into_iter().chain(std::iter::repeat(Entry::Var))) {
    for (k, &(x, to)) in fields.iter().enumerate() {
    for (n, levels) in found.prune.iter().cloned() {
    for end in [Val::ZERO, Val::ONE]
    for l in m.bound_from(cx, levels[0] + 1) {
    for s in c.clauses(face) {
    for t in form.map(|it| it.1).into_iter().flatten() {
    found.map_or_else(
    id: BlankId,
    if !again {
    if !at_variables(c, j.a, depth) || !at_variables(c, j.b, depth) {
    if !inverse.places.is_empty() && unrepeated(c, id, &mut inverse).is_none() {
    if !places.is_empty() {
    if (levels || j.types())
    if at.lv != own.env.lv {
    if c.cube_levels(c.row(id).cx).next().is_some() || arguments(c, spine).iter().any(cube) {
    if c.moves() != before {
    if el.m.offends(&ren, ty, cx.depth) {
    if el.m.offends(&ren, ty, cx.depth) {
    if flex == spine.head {
    if found.occurs && other.waits() {
    if found.projected && j.cx.late && record::split(c.host, spine) {
    if found.stays {
    if g == id || !seen.0.insert(g) || el.role(g) == Role::Free {
    if gets_its_place(c, inverse, stop) {
    if here && !c.offends(&inverse.ren, other, depth) {
    if inverse.ren.fields.iter().any(|it| it.1 >= own) {
    if j.cx.late && sheds(c, ren, other) {
    if let Some(&x) = found.doubtful.first()
    if let Some(found) = at_an_end(c, j, inverse, other, again) {
    if let Some(on) = owed {
    if let Some(Some(_)) = found.rigid {
    if let Some(term) = el.behind(g) {
    if let Some(tried) = on_its_faces(c, j, spine, now) {
    if let Some(tried) = one_element(c, j, spine) {
    if level >= cx.depth {
    if levels && !j.types() && now.neutral() {
    if levels.is_empty() {
    if now != both[1] && c.blocker(now).is_some() {
    if open.iter().any(Result::is_err) {
    if other.tag() == Tag::Lam || c.kind_of(other) == Some(Kind::ExtLam) {
    if pruned {
    inverse.ren.way = Way::Inner;
    inverse.resting = (gone.collect(), cx);
    inverse: &Inverse,
    inverse: &mut Inverse,
    invert(m, &spine, depth, Stage::Horizon)
    j.cx.depth += variables.len() as u32;
    j: Judgment,
    j: Judgment,
    j: Judgment,
    l: Level,
    let (before, mut waiting) = (c.moves(), false);
    let (began, mut found) = (c.meter.steps(), None);
    let (copy, ty) = (c.subst(copy, s), c.type_of_pair(j).unwrap_or(Val::NONE));
    let (cx, ty) = extended(c, id, (inverse.ren.dst - own.depth) as usize)?;
    let (cx, ty, last) = (el.m.row(id).cx, el.m.row(id).ty, el.stage() >= Stage::Last);
    let (cx, ty, last) = (el.m.row(id).cx, el.m.row(id).ty, el.stage() >= Stage::Last);
    let (dims, mut ren) = (unseen(c, inverse, other), inverse.ren.clone());
    let (id, depth) = (BlankId(c.aux(j.a)), j.cx.depth);
    let (id, flex, depth) = (spine.id, spine.applied(), j.cx.depth);
    let (id, said) = (spine.id, |it| Err(Tried::Said(it)));
    let (mut again, since) = (false, c.meter.steps());
    let (mut cx, mut ty) = (m.row(id).cx, m.row(id).ty);
    let (mut depth, mut ty, mut open) = (m.row(g).cx.depth, m.row(g).ty, Vec::new());
    let (mut other, mut term) = match folded {
    let (mut repeated, mut places) = (Vec::new(), Vec::new());
    let (mut terms, mut atoms) = (Vec::new(), Vec::new());
    let (own, [x, y]) = (c.row(id).cx, [j.a, j.b].map(|v| c.place_of(v).list));
    let (own, at) = (c.row(spine.id).cx, c.place_of(spine.head));
    let (own, last) = (c.row(id).cx, c.host.stage() >= Stage::Last);
    let (row, v) = (el.m.row(id), el.m.solution(id).expect("solved"));
    let (sub, before) = (c.type_of(spine.applied()), c.moves());
    let (subject, ty) = (told::blank(id), c.type_of(spine.applied()));
    let (subject, ty) = (told::blank(id), el.m.row(id).ty);
    let (terms, (k, body)) = (c.terms, c.terms.lams(c.text_in(v)));
    let (to, mut others) = (inverse.resting.0.swap_remove(k).1, inverse.places.clone());
    let (ty, mut owed, levels) = (c.force(ty), None, c.open_blanks()[1] > 0);
    let (View::Var(l), cx) = (c.view(x), inverse.resting.1) else {
    let [Err(sub), Err(other)] = subs else {
    let [met, now] = both.map(|v| c.host.as_a_solution(v));
    let all = (placed.into_iter()).chain((own.depth..).zip(applied.iter().map(|it| it.0)));
    let alone = c.read_back(&ren, v, ren.src).is_ok();
    let applied = arguments(c, spine);
    let before = c.moves();
    let began = el.m.meter.steps();
    let both = c
    let bound = bound.filter(|&l| binds(m.entry_at(own, l)));
    let bound = m
    let by = Vec::from_iter(levels.iter().zip(cx.depth..).map(new));
    let copy = c.replaced(v, &terms);
    let copy = m.replaced(ty, &by);
    let cube = |&(x, _): &(Val, bool)| matches!(c.view(x), View::Dim(_) | View::CofVar(_));
    let each = |&f: &Val| {
    let ends = c.ends_read();
    let entries = c.entries_at(own, placed.iter().map(|it| it.0));
    let family = el.m.force(ty).as_universe().is_none();
    let fields = std::mem::take(&mut ren.fields);
    let folded = [met, now]
    let form = el.lifts.forms_that_wait.iter().find(|it| it.0 == g);
    let found = invert(m, spine, depth, Stage::Walk);
    let found = match (el.m.sort_of(depth, v), el.m.view(v)) {
    let found = term;
    let found = within(c, |c| c, work, |c| scan::scan(c, j, inverse, other));
    let from = c.count(c.common(x, y));
    let gone = (inverse.ren.extra.sorted().into_iter()).filter(|it| resting.contains(&it.1));
    let here = flex == spine.head && c.place_of(flex) == c.row(id).cx.env;
    let here = here && (!other.meta() || c.may_be_kept(&inverse.ren, other));
    let here = here && other != Val::NONE && ends == c.ends_read();
    let here = here && term == found;
    let inside = c.mk(Kind::InS, 0, [other]);
    let kept = |m: &mut Machine, ren: &mut Ren, l| opened(m, ren, m.type_at(cx, l)).map(|_| false);
    let mut all = Vec::new();
    let mut apart = Vec::new();
    let mut dims = c.dimensions_met();
    let mut guards = c.guards_met();
    let mut inverse = match invert(c, spine, depth, stage) {
    let mut named = Vec::from_iter(waited.into_iter().filter_map(|on| match on {
    let mut open = Vec::new();
    let mut ren = inverse.ren.clone();
    let mut ren = Ren::bare(own);
    let mut ren = Ren::own(cx);
    let mut ren = Ren::own(cx);
    let mut resting = Vec::new();
    let mut waiting = false;
    let new = |(&l, to): (&u32, u32)| [l, to].map(|l| m.var(l as usize, Val::NONE)).into();
    let opened = |m: &mut Machine, ren: &mut Ren, v| {
    let out_of_scope = |level| Solvers::OutOfScope { subject, level };
    let own = c.row(id).cx.depth;
    let own = inverse.ren.home();
    let placed = c.placed(spine.id, at.list, prefix);
    let prefix = shared.min(depth);
    let pruned = cut(el, id, levels);
    let pruned = read && !apart.is_empty() && prune(c.host, id, apart);
    let read = (c.type_of_pair(j)).is_none_or(|ty| c.is_read(depth, ty) == conv::Reads::Yes);
    let ren = &mut inverse.ren;
    let ren = &mut inverse.ren;
    let ren = lacking(c, cx, &mut inverse.places, |m, ren, l| {
    let s = c.substitution(&mut atoms, Default::default());
    let shared = c.count(c.common(own.env.list, at.list));
    let Some((depth, v, level)) = at_its_end(el.m, row.cx.depth, row.ty, v) else {
    let Some(found) = found else {
    let Some(k) = inverse.resting.0.iter().position(|it| it.0 == l) else {
    let Some(mut ren) = lacking(el.m, cx, &mut levels, kept) else {
    let Some(waited) = el.waits_for(g) else {
    let spine = Spine::of(m, v).expect("a blank");
    let stage = c.host.stage();
    let stop = c.read(ren, v).expect_err("an offense");
    let stop = match opening(c, j, &mut inverse.ren, [other, ty]) {
    let sub = c.force(sub);
    let sub = match on_its_face(c, j, spine, other) {
    let subs = [on_its_face(c, j, x, j.b), on_its_face(c, j, y, j.a)];
    let tried = solve_by_reading(c, j, spine, both, &mut found);
    let ty = c.type_at(cx, to);
    let ty = c.type_of(flex);
    let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
    let ty = c.type_of_pair(j)?;
    let View::Lam(..) = c.view(v) else { return v };
    let View::Sub(base, face, partial) = c.view(sub) else {
    let work = if j.cx.late { u64::MAX } else { super::A_LOOK };
    let work = if j.cx.late { u64::MAX } else { super::A_LOOK };
    let x = c.open(x);
    let x = c.path(stop).last().expect("it");
    let x = if stage > Stage::Walk {
    levels.retain(|&l| l < cx.depth && el.m.entry_at(cx, l) != Entry::Dead);
    levels: &mut Vec<u32>,
    loop {
    lower(m, ren, own, places[0]);
    m: &mut Machine,
    m: &mut Machine,
    made: &mut Option<Tm>,
    match c.at_type(j, sub, |c, j| solve(c, j, spine, [inside; 2])) {
    match c.premise(j.cx, sub, x.applied(), y.applied()) {
    match found.rigid {
    match lies_in(el, id, depth, v, level) {
    match m.view(v) {
    match terms.app(body) {
    match waiting {
    match waiting {
    matches!(entry, Entry::Var | Entry::Dim | Entry::Cof)
    mut depth: u32,
    mut named: impl FnMut(&mut Machine, &mut Ren, u32) -> Option<bool>,
    mut ty: Val,
    mut v: Val,
    named.into_iter().any(|b| in_the_way(el, b, id, seen))
    None
    Ok(Inverse {
    open.into_iter().flatten().collect()
    other: Val,
    other: Val,
    others.retain(|&it| it != to);
    places: Vec<u32>,
    pruned
    pruned
    pub fn has_no_place_for(&self, l: u32) -> bool {
    pub fn sees_some_of(&self, m: &Machine, l: u32) -> bool {
    pub ren: Ren,
    pub repeated: Vec<u32>,
    record::contract_above(c.host, id);
    Refused(Solvers),
    ren.elements = c.host.stage() >= Stage::Last;
    ren.extra.extend(bound.map(|l| (l, l)));
    ren.extra.retain(|to| places.binary_search(&to).is_err());
    ren.fields.retain(|f| places.binary_search(&f.1).is_err());
    ren.prefix = ren.prefix.min(to);
    ren.stamp = m.stamp();
    resting: (Vec<(u32, u32)>, Cx),
    Said(Said),
    short(c, x, stage)
    Some(())
    Some((cx, ty))
    Some(ren)
    spine.frames[..spine.applied]
    spine: &Spine,
    spine: &Spine,
    term = c.as_found(own, term, if here { ty } else { Val::NONE });
    term = c.host.helpers_written_out(term);
    tried
    Tried::Said(if again {
    Tried::Said(Said::Is(false))
    Tried::Waits(word(why))
    true
    true
    v: Val,
    Vec::from_iter(c.path(stop))
    View, Way,
    Waits(u8),
    while !guards.is_empty() {
    while args > 0 {
    while let View::Proj(below, _) = m.view(v) {
    while let View::Proj(below, label) = m.view(field) {
    while ty.meta() {
    without(c, &mut inverse.ren, own, &inverse.places);
    without(m, &mut ren, cx, levels);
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if el.role(g) == Role::StandIn {
    } else {
    } else {
    } else {
    })
    })
    })
    })
    })
    }));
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
    };
    };
) -> Option<(u32, Val, Level)> {
) -> Option<Ren> {
) -> Option<Result<Tm, u32>> {
) -> Result<Option<BlankId>, Solvers> {
) -> Result<Tm, Tried> {
) -> Tried {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A blank at a pattern takes the other side (s5 §5.3, conditions 1 to 5).
/// `prune` of all levels from this one on.
/// `spine ≡ other`, of which the first is as the comparison met it.
/// A bare `out` of the blank is on the subtype's face what that states. `Ok`: that decides or waits. `Err`: it holds, and this is the
/// A blank that is applied as a path is on each face what its type states there.
/// A solution cannot name the dimensions that the blank does not see, so it is the value at their ends. Err: one dimension, on which the
/// A stand-in on the way to the offense does without what its term does not name.
/// A term that is not built yet may name what the lets of its context name.
/// At a type with one element the blank is that element.
/// By η at the subtype it is the blank against `in` of the other side.
/// Does the blank stand in the term behind the guard, or does the guard wait for it?
/// Does the value differ for good from its copy at new variables?
/// Drops these levels from an open blank, if its type allows; last of all, as it reads with calls opened.
/// Err: why the spine is no pattern. What may change that is noted.
/// none, the levels cannot go; true, it goes too; false, it stays.
/// Nothing goes to these places, which ascend.
/// Of `λ x̄. f x̄`: f.
/// Of a family of types: the type at new variables, with the depth there and its level.
/// subtype.
/// The blank stands at distinct variables.
/// The blank stands at variables, of which one is repeated.
/// The context of the blank with a variable for each argument, and the type there.
/// The dimensions that offend in the folded value, if nothing else does.
/// The folded reading offends.
/// The inverse of a spine.
/// The labels by which a field is reached from its variable.
/// The levels from `to` on are listed one by one.
/// The open blanks to which the faces of its type may compute it.
/// The places of repeated variables go, if the blank's type allows; last of all, with what rests on them.
/// The reading that opens calls; none if that costs too much for now.
/// The renaming of `cx` that lacks these levels, which ascend. `named` is asked of each later variable whose type names one of them:
/// The type does not convert with itself at new variables for those of these levels.
/// The universe of a solution, which was not known when it was found.
/// The variable of which the value is a field, however deep.
/// The variable that offends has lost its place for its type, which rests on nothing that goes.
/// Two bare `out`s of one blank: at one subtype, the blank's own pair.
/// Two values of one blank, at variables: it cannot read the places at which they differ.
/// value depends.
/// What is found for the blank, under the variables below `depth`, is to be a type of level `l`. `Ok(Some(b))`: that waits for `b`.
/// What stands at a place of a spine, as far as it is computed to tell whether it is a variable.
/// What the applications apply to, each with the node that abstracts it.
fn arguments(m: &Machine, spine: &Spine) -> Vec<(Val, bool)> {
fn at_an_end(
fn at_its_end(
fn binds(entry: Entry) -> bool {
fn cut(el: &mut El, id: BlankId, mut levels: Vec<u32>) -> bool {
fn gets_its_place(c: &mut C, inverse: &mut Inverse, stop: Stop) -> bool {
fn hangs_on(c: &mut C, mut j: Judgment, v: Val, variables: &[Val]) -> bool {
fn in_the_way(el: &mut El, g: BlankId, id: BlankId, seen: &mut (Set<BlankId>, Set<u64>)) -> bool {
fn lacking(
fn lies_in(
fn lower(m: &Machine, ren: &mut Ren, own: Cx, to: u32) {
fn named_on_its_faces(m: &mut Machine, g: BlankId) -> Vec<BlankId> {
fn on_its_face(c: &mut C, j: Judgment, spine: &Spine, other: Val) -> Result<Tried, Val> {
fn on_its_faces(c: &mut C, j: Judgment, spine: &Spine, other: Val) -> Option<Tried> {
fn one_element(c: &mut C, j: Judgment, spine: &Spine) -> Option<Tried> {
fn opened(
fn opening(c: &mut C, j: Judgment, ren: &mut Ren, [v, ty]: [Val; 2]) -> Option<Result<Tm, Stop>> {
fn path_of(m: &Machine, mut field: Val) -> Vec<Name> {
fn projected(m: &Machine, mut v: Val) -> Option<u32> {
fn prune_from(el: &mut El, id: BlankId, level: u32) -> bool {
fn refuse(c: &mut C, why: Solvers) -> Tried {
fn rests_on(m: &mut Machine, cx: Cx, ty: Val, levels: &[u32]) -> bool {
fn sheds(c: &mut C, ren: &Ren, v: Val) -> bool {
fn short(c: &mut Machine, v: Val, stage: Stage) -> Val {
fn solve_by_reading(
fn unrepeated(c: &mut C, id: BlankId, inverse: &mut Inverse) -> Option<()> {
fn unseen(c: &mut C, inverse: &Inverse, v: Val) -> Vec<u32> {
fn waits(why: Blocked) -> Tried {
fn without(m: &mut Machine, ren: &mut Ren, own: Cx, places: &[u32]) {
impl Inverse {
pub enum Tried {
pub fn as_an_entry(c: &mut Machine, x: Val, stage: Stage) -> Val {
pub fn at_variables(m: &mut Machine, v: Val, depth: u32) -> bool {
pub fn both_out(c: &mut C, j: Judgment, [x, y]: [&Spine; 2]) -> Option<Said> {
pub fn extended(m: &mut Machine, id: BlankId, mut args: usize) -> Option<(Cx, Val)> {
pub fn intersect(c: &mut C, j: Judgment) -> bool {
pub fn invert(c: &mut Machine, spine: &Spine, depth: u32, stage: Stage) -> Result<Inverse, u8> {
pub fn out(c: &mut C, j: Judgment, spine: &Spine, other: Val, free: bool) -> Tried {
pub fn owed_universe(el: &mut El, id: BlankId) -> Compared {
pub fn prune(el: &mut El, id: BlankId, levels: Vec<u32>) -> bool {
pub fn repeats(m: &mut Machine, spine: &Spine, depth: u32) -> bool {
pub fn solve(c: &mut C, j: Judgment, spine: &Spine, both: [Val; 2]) -> Tried {
pub struct Inverse {
use antt_tree::finding::Blocked;
use antt_tree::finding::parts::{Solvers, Sortless};
use antt_tree::made::Doing;
use antt_values::conv::{self, Answer, Conv, Judgment, Said};
use antt_values::hash::Set;
use antt_values::view::{Sort, within};
use antt_values::{
use crate::El;
use crate::told;
use crate::wait::{On, Role, Stage};
use super::scan;
use super::{C, Spine, UNDER_FACE, record, word};
use super::{Compared, Problem};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
