


































                            Face::Diag { lo, hi } => [lo, hi].map(dimension),
                            Face::End { dim, .. } => [dimension(dim), ts.add(Tm::I0)],
                            Face::End { dim, end: true } => [dimension(dim), ts.add(Tm::I1)],
                        (path.dims.iter()).fold(inner, |cx, &i| cx.bind(st, i, Val::INTERVAL));
                        _ => false,
                        continue;
                        let [r, s] = match face {
                        let cod = cod(&inner, st);
                        let dom = cx.lazy(st, parts[0]);
                        let there = under(&inner, st, ts.add(Tm::CofEq(r, s)))?;
                        on.face = nth;
                        on.root(&cx, st, con.ctor_ty, None);
                        on.root(&there, st, it, None);
                        self.face_around = face;
                        self.rows(&inner, st, body, &cod)
                        self.term(&inner, st, body, cod)
                        Some((cx.bind(st, x, dom), None))
                        Tm::App(..) => as_it_is && k == 0,
                        Tm::Spec(_) => true,
                        };
                    (_, Some(&value)) => return self.number(st, p, (value, 0, level)),
                    (_, Tm::Sys(_)) => Some((cx.clone(), Val::TOP)),
                    (on.con, on.face) = (0, 0);
                    (Some(k), _) => return (p.lets[k as usize], u32::MAX),
                    (Tm::CLam(x, _), _) => (cx.bind(st, x, Val::COF_SORT), None),
                    (Tm::ILam(x, _), _) => (cx.bind(st, x, Val::INTERVAL), None),
                    (Tm::Lam(x, _), Some(pi)) => (cx.bind(st, x, pi.0), None),
                    (Tm::LamP(face, _), _) if let Some(it) = proved(st, face, body) => it,
                    (Tm::SubTy(_, face, _), _) => under(cx, st, face).map(|it| (it, Val::TOP)),
                    (Tm::SubTy(_, face, _), Tm::Sys(_)) => Some((cx.clone(), cx.cof(st, face))),
                    *part = self.term(&inner, st, *part, None);
                    *part = self.term(cx, st, *part, its);
                    *part = self.term(if more == 0 { cx } else { &line }, st, *part, None);
                    *parts.last_mut().expect("rows") = self.system(&there, st, (rows, face), of);
                    _ => None,
                    _ => None,
                    _ => None,
                    _ => parts.extend([1, level]),
                    _ => return t,
                    _ => {
                    arguments.push(x);
                    arguments.push(x);
                    false => ts.rebuild(t, &parts),
                    fields = fields.zip(x).map(|(all, x)| all.advance(x));
                    fields = fields.zip(x).map(|(all, x)| all.advance(x));
                    for (&(face, it), nth) in path.boundary.iter().zip(0..) {
                    head = f;
                    head = f;
                    head = ts.add(Tm::App(head, x));
                    inner = inner.bind(st, ts.field(fields, k).0, ty);
                    let at = (part, under + more, around);
                    let dimension = |i| ts.add(Tm::Var(Ix(con.dims - 1 - i)));
                    let inner =
                    let inner = on.fields(&inner, st, con.fields);
                    let its = fields.as_ref().and_then(|it| it.next_type(st));
                    let its = fields.as_ref().and_then(|it| it.next_type(st));
                    let its = its.filter(|_| k + 1 < named.len());
                    let of = Some(there.lazy(st, parts[0]));
                    let pi = cx.theory().put_all(st, pi?.1);
                    let pi = pi.filter(|_| !arguments.is_empty());
                    let pi = pi_of(st, ty);
                    let pi = pi_of(st, ty);
                    let read = match node {
                    let short = its.filter(|_| self.size(st, *part) <= MOST_CHECKED);
                    let Some(path) = &con.path else {
                    let ty = inner.lazy(st, *part);
                    let x = its.and_then(|its| self.short_at(st, p, &to.cx, here(x), its));
                    let x = pi.and_then(|pi| self.short_at(st, p, &to.cx, here(x), pi.0));
                    let x = self.term(cx, st, x, pi.map(|it| it.0));
                    let x = short.map(|_| if_named(cx, st, named[k], *part));
                    let x = x.map(|x| if_named(&to.cx, st, named[k], x));
                    None => b,
                    None => cx.check_sort(st, whole).is_ok() || cx.infer(st, whole).is_ok(),
                    None => {
                    on.con = k;
                    on.root(&inner, st, path.sort_tm, None);
                    parts.push(self.named(st, p, at, (dropped, read), done));
                    self.around.insert(cx.lvl().0, parts[1]);
                    self.bind(st, p, to, (part, under + more, around), None);
                    self.bind(st, p, to, here(x), its);
                    self.bind(st, p, to, here(x), pi.map(|it| it.0));
                    Some((inner, None)) => self.term(&inner, st, b, None),
                    Some((inner, Some(face))) => self.system(&inner, st, (b, face), None),
                    Some(face) => {
                    Some(st.inst(pi, x))
                    Some(ty) => cx.check(st, whole, ty).is_ok(),
                    Some(View::Ext(it)) => Some(it).filter(|it| st.m.binds(*it) == 1),
                    Some(View::SubTy([of, ..])) => Some(of),
                    Tm::PrfType(face) => proved(st, face, b),
                    true => t,
                    ty = pi.map(|pi| codomain(cx, st, pi.1, x));
                    ty = pi.zip(x).map(|(pi, x)| codomain(&to.cx, st, pi.1, x));
                    }
                    }
                    }
                    }
                    };
                    };
                && match ty {
                (decl.sorts.iter()).for_each(|it| _ = on.root(&cx, st, it.formation_ty, None));
                *it = self.term(&there, st, *it, ty);
                *parts.last_mut().expect("a body") = match left {
                *places += 1;
                *places == 1
                bound = self.with_parts_bound(cx, st, (t, ty), false);
                def.body.held().map(|it| on.root(&cx, st, it, Some(ty)));
                for (k, &(part, more)) in old.iter().enumerate() {
                for (k, (x, _)) in ts.children_under(t).into_iter().enumerate() {
                for (k, con) in (1..).zip(&decl.cons) {
                for (k, part) in parts.iter_mut().enumerate() {
                for (k, part) in parts.iter_mut().enumerate() {
                for (part, (_, more)) in parts.iter_mut().zip(ts.children_under(t)) {
                for (part, more) in ts.children_under(t) {
                for x in arguments.into_iter().rev() {
                head = self.term(cx, st, head, None);
                if let Some((there, face)) = there {
                if self.size(st, value) >= LARGE && has_one_type(ts, value) {
                let (inner, left) = match (ts.get(t), pi) {
                let (mut head, mut arguments) = (t, Vec::new());
                let (mut head, mut arguments) = (t, Vec::new());
                let cod = |cx: &KCxt, st: &mut Reader<'_, '_>| {
                let cx = on.parameters(&cx, st, decl.formation_ty, decl.nparams());
                let decl = g.data(d)?;
                let decl = g.record(r)?;
                let def = g.def(d)?;
                let face = u32::from(has_a_face(ts, t));
                let from = cx.eval(st, parts[0]);
                let head = self.short(st, p, here(head));
                let inner = cx.bind(st, x, Val::INTERVAL);
                let inner = cx.define(st, x, of, it);
                let inner = match ts.get(a) {
                let inner = on.parameters(&cx, st, decl.sorts[0].formation_ty, decl.nparams());
                let it = cx.lazy(st, parts[1]);
                let labels = (0..fs.len()).map(|k| ts.name_str(ts.field(fs, k).0));
                let level = around - 1 - (i - under);
                let line = cx.bind(st, ts.name("i"), Val::INTERVAL);
                let line = cx.bind(st, ts.name("i"), Val::INTERVAL);
                let long = self.size(st, *it) > LONG;
                let mut fields = ty.and_then(|ty| fields_of(st, node, ty));
                let mut fields = ty.and_then(|ty| fields_of(st, node, ty));
                let mut inner = cx.clone();
                let mut parts = Vec::new();
                let mut ty = head.and_then(|it| to.cx.infer(st, it).ok());
                let mut ty = small.then(|| cx.infer(st, head).ok()).flatten();
                let named = (fields.as_ref()).map_or(Vec::new(), |it| it.named_later(st));
                let named = (fields.as_ref()).map_or(Vec::new(), |it| it.named_later(st));
                let of = cx.lazy(st, parts[0]);
                let of = cx.lazy(st, parts[0]);
                let of = match ty.map(|ty| view(st, ty)) {
                let of = match ty.map(|ty| view(st, ty)) {
                let of = of.filter(|&a| p.faces == 0 || to.cx.check_sort(st, a).is_ok());
                let of = of.map(|a| to.cx.lazy(st, a));
                let of = of.map(|it| st.dims(it, &[inner.value(st, 0)]));
                let of = self.short(st, p, here(a));
                let of = short.then(|| st.eval(there, parts[2]));
                let old = ts.children_under(t);
                let pi = pi_of(st, ty);
                let places = p.places.entry(number).or_default();
                let short = self.size(st, parts[2]) <= MOST_CHECKED;
                let small = self.size(st, head) <= LONG;
                let there = match (ts.get(t), ts.get(rows)) {
                let there = st.m.push_on(cx.env(), from);
                let ty = cx.lazy(st, ty);
                let ty = long.then(|| ty(&there, st)).flatten();
                let ty = on.root(&cx, st, def.ty, None);
                let x = inner.value(st, 0);
                match (level.checked_sub(p.base), self.around.get(&level)) {
                match old.iter().map(|it| it.0).eq(parts.iter().copied()) {
                names = under - 1 - i;
                on.fields(&cx, st, decl.fields);
                own = format!("{:?}", Vec::from_iter(labels));
                own = levels(ls);
                own = levels(ls);
                p.faces += face;
                p.faces -= face;
                p.repeats |= *places > 1;
                parts.extend([0, i]);
                parts.extend([data.0, k]);
                parts.push(it);
                parts[0] = self.term(&inner, st, body, of);
                parts[0] = self.term(cx, st, a, None);
                parts[0] = self.term(cx, st, a, None);
                parts[0] = self.term(cx, st, a, None);
                parts[0] = self.term(cx, st, a, None);
                parts[0] = self.term(cx, st, it, of);
                parts[1] = match inner {
                parts[1] = self.term(cx, st, it, Some(of));
                parts[1] = self.term(cx, st, value, Some(of));
                parts[2] = self.term(&inner, st, body, ty);
                parts[2] = self.term(&line, st, parts[2], None);
                parts[3] = self.term(cx, st, parts[3], of);
                return head;
                return self.rows(cx, st, t, &|cx, st| Some(cx.theory().put_all(st, ty?)));
                self.around.remove(&cx.lvl().0);
                self.bind(st, p, to, here(a), None);
                self.bind(st, p, to, here(head), None);
                self.bind(st, p, to, here(it), of);
                self.count(st, p, (part, under + more, around));
                self.item == ItemRef::Data(data)
                self.names = names - bound.lets.len() as u32;
                unreachable!("a binder for each parameter")
                while let Some(x) = arguments.pop() {
                while let Tm::App(f, x) = ts.get(head) {
                while let Tm::App(f, x) = ts.get(head) {
                |body, &(x, [ty, value]): &(_, [TmId; 2])| ts.add(Tm::Let(x, ty, value, body));
                }
                }
                }
                }
                }
                }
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
                };
                };
                };
                };
                };
                };
                };
            (_, Some(&level)) => variable(level),
            (cx, rest) = (cx.bind(st, x, dom), b);
            (node, _) => {
            (Tm::Var(Ix(i)), _) if i >= under => variable(around - 1 - (i - under)),
            ..Parts::default()
            .filter(|_| names >= under && !as_it_is);
            .get(&number)
            .let_of
            // (what these bind is a dimension)
            _ => !matches!(self.item, ItemRef::Def(_)),
            _ => return t,
            _ => {
            _ => {}
            all,
            around,
            base,
            body: t,
            by_a_place: false,
            by_places,
            con,
            cx.bind(st, x, ty)
            cx: cx.clone(),
            face,
            face_around,
            false => p.seen.insert(at),
            for (part, more) in self.ts.children_under(t) {
            head = f;
            if !holds {
            if let (Some(there), [_, it]) = (under_the_value(cx, st, face), row) {
            it @ (Tm::CofSym(_) | Tm::Meta(_)) => own = format!("{it:?}"),
            item,
            ItemRef::Data(d) => {
            ItemRef::Def(d) => {
            ItemRef::Record(r) => {
            left,
            let (number, its) = self.number(st, p, (part, under + more, around));
            let (x, of) = (ts.name(&format!("t{}", self.names)), to.cx.lazy(st, ty));
            let (x, ty) = self.ts.field(all, k);
            let [around, own] = [around, cx.cof(st, row[0])].map(|it| st.m.force(it));
            let dom = cx.lazy(st, a);
            let face = st.m.cof_and(around, own);
            let holds = self.size(st, whole) <= MOST_CHECKED
            let inner = there.or_else(|| matches!(ts.get(body), Tm::Sys(_)).then(|| cx.clone()))?;
            let it = to.cx.lazy(st, value);
            let left = there.is_none().then(|| cx.cof(st, face));
            let number = self.number(st, p, (value, 0, level)).0;
            let one =
            let proofs = inner.eval(st, ts.add(Tm::PrfType(face)));
            let there = under(cx, st, face);
            let Tm::Pi(x, a, b) = self.ts.get(rest) else {
            let ty = cx.lazy(st, ty);
            let ty = self.root(&cx, st, ty, None);
            let whole = around(&bound.lets, bound.body);
            lets.iter().rev().fold(body, one)
            lets: Vec::new(),
            names = names.min(its);
            names,
            node @ (Tm::Con(..) | Tm::Rec(_)) if typed => {
            node @ (Tm::Rec(_) | Tm::Con(..)) => {
            nodes,
            None => (self.short(st, p, at)).and_then(|it| Some((it, to.cx.infer(st, it).ok()?))),
            nothing_repeats_at,
            p.entered.insert(number)
            p.let_of.entry(number).or_insert(level);
            p.let_of.insert(number, p.base + p.lets.len() as u32);
            p.lets.push(number);
            p.seen.insert(at)
            parts.extend([number, more]);
            repeats: true,
            return known;
            return known;
            return known;
            return self.below(cx, st, t, ty);
            return t;
            return t;
            return;
            return;
            return;
            return;
            return;
            return;
            self.bind(st, p, &mut to, (t, 0, base), ty);
            self.names += 1;
            sizes,
            Some((inner.define(st, ts.name("_"), proofs, Val::STAR), left))
            Some(ty) => (self.short_at(st, p, &to.cx, at, ty)).map(|it| (it, ty)),
            String::from_iter((0..ls.len()).map(|k| format!("{:?}", ts.level_arg(ls, k))))
            Tm::App(..) => {
            Tm::App(..) if typed => {
            Tm::Coe(..) => {
            Tm::Con(c, _) => parts.extend([c.data.0, c.con]),
            Tm::DataTy(SortRef { data, .. }, _) | Tm::Con(ConRef { data, .. }, _) => {
            Tm::DataTy(SortRef { data, sort: k }, ls)
            Tm::Def(..) | Tm::Elim(..) | Tm::RecordTy(..) | Tm::RecTy(_) | Tm::Let(..) => false,
            Tm::Def(DefId(it), ls) | Tm::RecordTy(RecordId(it), ls) => {
            Tm::ExtLam(x, body) => {
            Tm::InS(it) => {
            Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) => true,
            Tm::Lam(_, body) | Tm::ILam(_, body) | Tm::CLam(_, body) | Tm::LamP(_, body) => {
            Tm::Let(x, a, value, body) => {
            Tm::Lit(l) => own = ts.with_lit(l, |it| format!("{:?}{:?}", it.ext, it.bytes)),
            Tm::Pi(x, a, b) => {
            Tm::Proj(..) | Tm::OutS(_) | Tm::Ext(..) | Tm::ExtApp(_) => {
            Tm::Proj(_, f) => own = ts.name_str(f).to_string(),
            Tm::RecTy(fields) => {
            Tm::RecTy(fs) | Tm::Rec(fs) => {
            Tm::SubTy(..) | Tm::Sys(_) | Tm::Ext(..) | Tm::ExtBody(..) => true,
            Tm::SubTy(a, _, rows) | Tm::ExtBody(a, rows) => {
            Tm::Sys(_) => {
            Tm::The(a, it) => {
            Tm::The(a, it) if typed => {
            Tm::Type(l) => own = format!("{:?}", ts.get_level(l)),
            Tm::Var(Ix(i)) => {
            Tm::Var(Ix(i)) if i < under => {
            to.by_a_place |= checked;
            to.cx = to.cx.define(st, x, of, it);
            to.lets.push((x, [ty, value]));
            true => {
            ts,
            | Tm::Elim(SortRef { data, sort: k }, ls)
            | Tm::PathCon(ConRef { data, con: k }, ls) => {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (0..all.len()).fold(cx.clone(), |cx, k| {
        (dropped, as_it_is): (u32, bool),
        (p.faces == 0 || cx.check(st, short, ty).is_ok()).then_some(short)
        (self.all).insert((t, cx.lvl().0 + self.face, self.con), short);
        (self.around).extend(values.filter(|it| !is_checked(ts, it.1)));
        (self.size(st, short) <= LONG).then_some(short)
        (st.m.keeps_folded, st.m.lazily, st.meets_no_meta) = (true, true, true);
        (t, face): (TmId, Val),
        (t, ty): (TmId, Option<Val>),
        ..g.limits()
        .ok()?
        .ok()?
        .then(|| Tele::of_con(ty, c))
        // (it has no count if it stood first with a variable for a value that it writes out here)
        // (under a proof of the face; where that has several clauses, only the rows of a system are read, each where both hold)
        // (what cannot be gone into gets its `let`s around it)
        // (what has its type from one place may stand at another type elsewhere)
        // (what it holds beside its parts: numbers in front of theirs, and the rest as a text)
        _ => None,
        _ => true,
        around(&bound.lets, body)
        at @ (t, under, around): At,
        at @ (t, under, around): At,
        at: At,
        at: At,
        by_places: bool,
        cx
        cx: &KCxt,
        cx: &KCxt,
        cx: &KCxt,
        cx: &KCxt,
        done.insert((at, as_it_is), new);
        done: &mut Map<(At, bool), TmId>,
        for (level, value) in self.around.clone() {
        for (part, more) in ts.children_under(t) {
        for _ in 0..n {
        for row in parts.chunks_mut(2) {
        if !(if moves {
        if !moves || no_term || once || checked && (!typed || ty.is_none()) {
        if !shut && self.keeps_its_form(t) || self.nothing_repeats_at == Some(cx.lvl().0) {
        if bound.by_a_place {
        if first {
        if let Some(&known) = done.get(&(at, as_it_is)) {
        if let Some(&known) = p.known.get(&at) {
        if let Some(&known) = self.sizes.get(&t) {
        if moves && p.let_of.contains_key(&number) {
        if p.repeats {
        if self.size(st, t) < LARGE {
        if self.size(st, t) < LARGE {
        if self.size(st, t) <= LONG {
        if self.size(st, t) <= LONG || self.left == 0 {
        if self.size(st, ty) < self.size(st, t) {
        known
        let (con, face, around, sizes, names, all, nodes) = Default::default();
        let (cx, left) = (KCxt::empty(), MOST);
        let (face_around, nothing_repeats_at) = (Val::TOP, None);
        let (mut bound, names) = (self.with_parts_bound(cx, st, (t, ty), true), self.names);
        let (mut cx, mut rest) = (cx.clone(), self.root(cx, st, ty, None));
        let (number, names) = self.number(st, p, at);
        let (number, names) = self.number(st, p, at);
        let (ts, (number, names)) = (self.ts, self.number(st, p, at));
        let (ts, (t, under, around)) = (self.ts, at);
        let (ts, mut names, mut parts) = (self.ts, u32::MAX, Vec::new());
        let around = std::mem::replace(&mut self.face_around, Val::TOP);
        let around = |lets: &Lets, body| {
        let base = cx.lvl().0;
        let body = self.below(&bound.cx, st, bound.body, ty);
        let checked = is_checked(ts, t);
        let depth = p.base + p.lets.len() as u32 + under - dropped;
        let first = match may_move {
        let found = match ty.filter(|_| checked) {
        let here = (!bound.repeats).then_some(cx.lvl().0);
        let here = |part| (part, under, around);
        let its = p
        let key = (std::mem::discriminant(&ts.get(t)), own, parts);
        let known = (*p.numbers.entry(key).or_insert(next), names);
        let levels = cx.lvl().0..;
        let levels = |ls: LevelArgs| {
        let may_move = names >= under;
        let moves = names >= under;
        let mut head = t;
        let mut on = Long {
        let mut own = String::new();
        let mut parts = self.ts.children(t);
        let mut parts = Vec::from_iter(ts.children_under(t).into_iter().map(|it| it.0));
        let mut to = Bound {
        let new = match (ts.get(t), its) {
        let next = p.numbers.len() as u32;
        let no_term = matches!(ts.get(t), Tm::Sys(_) | Tm::Spec(_) | Tm::ExtBody(..));
        let of = (ty, 0, to.cx.lvl().0);
        let once = p.places.get(&number).is_none_or(|it| *it < 2);
        let outer = std::mem::replace(&mut self.nothing_repeats_at, here);
        let p = &mut Parts {
        let parts = self.ts.children_under(t).into_iter();
        let proved = |st: &mut Reader<'_, '_>, face, body| {
        let short = self.named(st, p, at, (at.1, false), &mut Map::default());
        let short = self.short(st, p, at)?;
        let short = self.term(cx, st, t, ty);
        let short = self.term(cx, st, t, ty);
        let shut = matches!(self.ts.get(t), Tm::LamP(face, _) if under(cx, st, face).is_none());
        let size = parts.fold(1u64, |n, it| n.saturating_add(self.size(st, it.0)));
        let Some((value, ty)) = found else {
        let ts = self.ts;
        let ts = self.ts;
        let ty = self.named(st, p, of, (0, false), &mut Map::default());
        let ty = to.cx.quote(st, ty);
        let typed = moves && p.by_places;
        let values = levels.zip(bound.lets.iter().map(|it| it.1[1]));
        let variable = |level: u32| ts.add(Tm::Var(Ix(depth - 1 - level)));
        match item {
        match self.ts.get(head) {
        match ts.get(t) {
        match ts.get(t) {
        match ts.get(t) {
        max_steps: g.limits().max_steps.min(STEPS),
        new
        None => Some(cx.clone()),
        p.known.insert(at, known);
        p.seen.clear();
        p: &mut Parts,
        p: &mut Parts,
        p: &mut Parts,
        p: &mut Parts,
        return st.record_tele(ty);
        self.around.split_off(&cx.lvl().0);
        self.count(st, p, (t, 0, base));
        self.face_around = face;
        self.face_around = Val::TOP;
        self.left -= 1;
        self.nodes = self.nodes.saturating_add(self.size(st, short));
        self.nothing_repeats_at = outer;
        self.sizes.insert(t, size);
        self.ts.rebuild(t, &parts)
        short
        short
        size
        Some((on.all, on.nodes))
        Some(all) => (all.into_iter().map(|it| Some(it.1))).reduce(|_, _| None)?,
        st.probe_stack();
        st.probe_stack();
        st.probe_stack();
        st.probe_stack();
        st.probe_stack();
        st.probe_stack();
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        stack,
        t = body;
        t: TmId,
        Tm::Con(..) | Tm::Rec(_) | Tm::Lam(..) | Tm::ExtLam(..)
        Tm::InS(_) | Tm::Sys(_) | Tm::VIn(..) | Tm::Box(..)
        Tm::Let(..) | Tm::The(..) | Tm::Lam(..) | Tm::App(..) | Tm::Con(..) => false,
        Tm::Pi(_, a, _) => matches!(ts.get(a), Tm::PrfType(_)),
        Tm::RecTy(_) | Tm::Rec(_) | Tm::Proj(..) | Tm::Coe(..) | Tm::Bind(..) => false,
        to
        to.body = self.named(st, p, (t, 0, base), (0, false), &mut Map::default());
        to.repeats = p.repeats;
        to: &mut Bound,
        ts.get(t),
        ts.get(t),
        ts.rebuild(t, &parts)
        ty: &dyn Fn(&KCxt, &mut Reader<'_, '_>) -> Option<Val>,
        ty: Option<Val>,
        ty: Option<Val>,
        ty: Val,
        View::Pi { dom, cod, .. } => Some((dom, cod)),
        visits(st);
        visits(st);
        visits(st);
        visits(st);
        while let Tm::App(f, _) = self.ts.get(head) {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }) {
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    !(binds || put_in || is_checked(ts, t))
    )
    ) -> (u32, u32) {
    ) -> Bound {
    ) -> Option<TmId> {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) {
    );
    // (a panic here is dropped: the item prints without lets)
    /// [`Self::term`]; if it is a system, it stands under `face`.
    /// `as_it_is`: its form is read, so no name may stand for it.
    /// `by_places`: also what can only be checked gets a name, at the type of its first place.
    /// `t` with its parts shortened, as far as their contexts are known: a part under a face is gone into only where the face holds.
    /// `ty`: the type of `t`, if that is known.
    /// a declaration's forms are read off its text
    /// a face that holds at the system in hand, and that its context does not assume
    /// A node that names no binder below the root, if it is short under the `let`s so far.
    /// A system, each row under its face and the one around, if that has one clause. `ty`: the type there.
    /// and its face
    /// how many faces the node in hand stands under: it may have no type where they do not hold
    /// how many have been given
    /// how many more long terms are gone into
    /// No `let` may stand around it.
    /// one of them has its type from a place at which it stands
    /// some part that could move stands twice
    /// The `let`s for the parts of a node, and then for the node. `ty`: the type at its place, if that is known.
    /// The context under the first `n` binders of `ty`.
    /// the depth of an enclosing term in which no movable part is repeated: a subterm at that depth needs no lets
    /// the level of the `let` that has it
    /// The node under the `let`s so far, without the first `dropped` binders below the root, which it does not name.
    /// the number, and the outermost binder below the root that the node names
    /// the numbers that have been gone into
    /// the path constructor in hand
    /// The same, if it may be taken for an element of `ty`.
    /// the values of the `let`s around the term in hand that have one type, by their levels
    /// the variables around the root, without the new `let`s
    /// trees that are equal have one number
    /// What is evaluated has been shortened, since a term is evaluated as a tree.
    all: Shortened,
    around: BTreeMap<u32, TmId>,
    base: u32,
    body: TmId,
    by_a_place: bool,
    by_places: bool,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    con: u32,
    ConRef, DefId, Fields, Ix, LevelArgs, Name, RecordId, SortRef, Terms, Tm, TmId,
    crate::values::has_a_kernel(g).ok()?;
    cx: KCxt,
    entered: Set<u32>,
    face: u32,
    face_around: Val,
    faces: u32,
    fn below(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, t: TmId, ty: Option<Val>) -> TmId {
    fn bind(
    fn count(&mut self, st: &mut Reader<'_, '_>, p: &mut Parts, at @ (t, under, around): At) {
    fn fields(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, all: Fields) -> KCxt {
    fn keeps_its_form(&self, t: TmId) -> bool {
    fn named(
    fn number(
    fn parameters(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, ty: TmId, n: usize) -> KCxt {
    fn root(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, t: TmId, ty: Option<Val>) -> TmId {
    fn rows(
    fn short(&mut self, st: &mut Reader<'_, '_>, p: &mut Parts, at: At) -> Option<TmId> {
    fn short_at(
    fn size(&mut self, st: &mut Reader<'_, '_>, t: TmId) -> u64 {
    fn system(
    fn term(&mut self, cx: &KCxt, st: &mut Reader<'_, '_>, t: TmId, ty: Option<Val>) -> TmId {
    fn with_parts_bound(
    if named { cx.lazy(st, x) } else { Val::STAR }
    item: ItemRef,
    known: Map<At, (u32, u32)>,
    left: u32,
    let binds = matches!(ts.get(t), Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..));
    let face = cx.cof(st, face);
    let found = || crate::values::over_the_items(g, limits, work);
    let limits = Limits {
    let put_in = matches!(
    let Tm::Con(c, _) = node else {
    let ts = g.terms();
    let ty = st.head_in_a_share(ty);
    let work = |st: &mut Reader<'_, '_>| {
    let x = if_named(cx, st, st.names_its_variable(pi), x);
    let_of: Map<u32, u32>,
    lets: Lets,
    lets: Vec<u32>,
    match cx.split(st, face) {
    match ts.get(t) {
    match view(st, ty?) {
    matches!(
    matches!(st.m.view(ty), Form::Data(d, ..) if st.m.outer_id(d.0).1 == c.data.0)
    names: u32,
    nodes: u64,
    nothing_repeats_at: Option<u32>,
    numbers: Map<(std::mem::Discriminant<Tm>, String, Vec<u32>), u32>,
    places: Map<u32, u32>,
    reason = "a print of what the kernel holds, of which nothing is kept"
    repeats: bool,
    repeats: bool,
    seen: Set<At>,
    sizes: Map<TmId, u64>,
    st.inst(pi, x)
    st.m.meter.tick_steps(1);
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(found))
    ts: &'t Terms,
    under_the_value(cx, st, face)
    while let Tm::Let(.., body) = ts.get(t) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#[derive(Default)]
#[expect(
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A term is a graph and a text is a tree. Where the tree is too long to print, the large parts that stand at several places are bound by `let`s, at the types that
//! the kernel's rules give them.
/// `None`: a limit was met.
/// A node is visited, for a whole step.
/// A node, the binders over it below the root, and the variables around the root.
/// A term under new `let`s.
/// Each with its name, type and value.
/// For [`antt_text::session::print_items_with_lets`]: the short form of each term that the print of `item` writes, and how many nodes they have then.
/// How many long terms of one item are gone into.
/// It has a type only where one is given.
/// Its place has no say in its type.
/// Some of its parts may stand under a face.
/// The codomain at `x`, which is evaluated only if it is named there.
/// The context under `face`, if that has one clause.
/// The domain of a function type, and the type itself.
/// The fewest nodes of a part that gets a name.
/// The most nodes of a term that is typed whole.
/// The steps that one item may take: a step for each node that is visited, and those of typing.
/// The types of the parts of a record or of a constructor's application at `ty`.
/// What is known of the parts below one root.
const LARGE: u64 = 32;
const MOST: u32 = 4096;
const MOST_CHECKED: u64 = 1 << 18;
const STEPS: u64 = 1 << 24;
fn codomain(cx: &KCxt, st: &mut Reader<'_, '_>, pi: Val, x: TmId) -> Val {
fn fields_of(st: &mut Reader<'_, '_>, node: Tm, ty: Val) -> Option<Tele> {
fn has_a_face(ts: &Terms, t: TmId) -> bool {
fn has_one_type(ts: &Terms, mut t: TmId) -> bool {
fn if_named(cx: &KCxt, st: &mut Reader<'_, '_>, named: bool, x: TmId) -> Val {
fn is_checked(ts: &Terms, t: TmId) -> bool {
fn pi_of(st: &mut Reader<'_, '_>, ty: Option<Val>) -> Option<(Val, Val)> {
fn under(cx: &KCxt, st: &mut Reader<'_, '_>, face: TmId) -> Option<KCxt> {
fn under_the_value(cx: &KCxt, st: &mut Reader<'_, '_>, face: Val) -> Option<KCxt> {
fn visits(st: &mut Reader<'_, '_>) {
impl Long<'_> {
pub fn shortened(g: &Globals, item: ItemRef, stack: StackBudget) -> Option<(Shortened, u64)> {
struct Bound {
struct Long<'t> {
struct Parts {
type At = (TmId, u32, u32);
type Lets = Vec<(Name, [TmId; 2])>;
use antt_terms::data::Face;
use antt_terms::globals::ItemRef;
use antt_terms::store::Limits;
use antt_terms::syntax::{
use antt_terms::{Globals, StackBudget};
use antt_text::hashed::{Map, Set};
use antt_text::session::{LONG, Shortened};
use crate::elab::shows::kcx::{Form, KCxt, Reader, Tele, Val, View, view};
use std::collections::BTreeMap;
}
}
}
}
}
}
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
