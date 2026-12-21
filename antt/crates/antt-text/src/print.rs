
































































































































                                0 => h,
                                1 => n.fresh(h),
                                _ => Arc::from("‹hidden›"),
                                n.rollback(m);
                                out.push(' ');
                                reserved.retain(|(_, u)| *u <= m);
                            "_".into()
                            if k > 0 {
                            if m <= n.undo.len() && n.marks.last().is_none_or(|&last| last <= m) {
                            let h: Arc<str> = Arc::from(HINTS[rng.below(HINTS.len())]);
                            let i = rng.below(n.len());
                            let mark = *n.marks.last().unwrap();
                            let nm = match rng.below(3) {
                            let x = self.fresh(names, binders[0]);
                            let x = self.fresh(names, x);
                            marks.retain(|&m| m <= n.mark());
                            n.pop();
                            n.rename(i, nm);
                            names.fresh(Arc::from(HINTS[rng.below(HINTS.len())]))
                            names.pop();
                            names.push(x);
                            None => to.names.push_new(label),
                            out.push(')');
                            out.push_str(", ");
                            out.push_str("Path ");
                            out.push_str("PathP (");
                            out.push_str(&format!("{}. ", self.q(&x)));
                            out.push_str(&self.q(&x));
                            reserved.retain(|(_, u)| *u <= mark);
                            self.go(names, floor, a, Prec::Binder, out);
                            self.go(names, floor, a, Prec::Proj, out);
                            Some(labels) => labels.push_new(label),
                            x
                            }
                            }
                            };
                        && let Some((head, _)) = def.name.split_once('.')
                        // (field i stands under the i fields before it)
                        // (some positions give their names up together, and each takes a new one)
                        // the binders stay in scope over the faces
                        // the endpoints do not mention the binder: printed in its scope unchanged
                        // the tube in parentheses, then the side — as coe writes (z. A) t
                        _ => break,
                        for (k, &x) in binders.iter().enumerate() {
                        for _ in 0..binders.len() {
                        hides[i] = later;
                        if !n.is_empty() {
                        if !n.is_empty() {
                        if dependent {
                        if i > 0 {
                        if let Some(m) = marks.pop() {
                        later |= past > i as u32;
                        let (past, visited) = self.free.borrow_mut().past(ts, ts.field(fs, i).1);
                        let dependent = occurs(ts, a, 0);
                        let group: Vec<usize> = (0..n.len()).filter(|_| rng.coin(3)).collect();
                        let h: Arc<str> = Arc::from(HINTS[rng.below(HINTS.len())]);
                        let h: Arc<str> = Arc::from(HINTS[rng.below(HINTS.len())]);
                        let label = ts.name_str(f);
                        let nm = if rng.coin(2) { h } else { n.fresh(h) };
                        let x = if dependent {
                        let x = names.fresh("x".into());
                        match &mut to.labels {
                        n.push(nm);
                        n.reassign(&group, &group, true, |names, _| {
                        n.reserve(&h);
                        names.pop();
                        names.push("_".into());
                        names.push(x);
                        names.push(x);
                        out.push(' ');
                        out.push(' ');
                        out.push(' ');
                        out.push('(');
                        out.push(')');
                        out.push_str(") ");
                        out.push_str(") ");
                        out.push_str(", ");
                        out.push_str(". ");
                        out.push_str("Ext (");
                        out.push_str(&format!("({} : ", self.q(&x)));
                        out.push_str(&self.level(&ts.level_arg(args, i)));
                        reserved.push((h, n.undo.len()));
                        self.go(names, floor, a, Prec::Binder, out);
                        self.go(names, floor, a, Prec::Binder, out);
                        self.go(names, floor, a, Prec::Or, out);
                        self.go(names, floor, a0, Prec::Proj, out);
                        self.go(names, floor, a1, Prec::Proj, out);
                        self.go(names, floor, a[k + 2], Prec::Proj, out);
                        self.go(names, floor, sys, Prec::Atom, out);
                        self.tube(names, floor, a[k + 1], out);
                        self.tube(names, floor, a[k + 1], out);
                        self.walked.set(self.walked.get() + visited);
                        Tm::CLam(x, b) => ("𝔽", x, b),
                        Tm::ILam(x, b) => ("𝕀", x, b),
                        to.names.push_new(Arc::from(head));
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
                        });
                        };
                    "box "
                    "cap "
                    "held_from({b}, {nearer}) after {what}; names {:?}",
                    "position {p} does not hold {name} after {what}"
                    "position {p} of {name} past the end after {what}"
                    "{}.{}",
                    &*n.names[p], &**name,
                    &mut self.free.borrow_mut(),
                    &mut self.times_uses.borrow_mut(),
                    (n.names.iter().skip(nearer)).filter(|t| ***t == *b && &*b != "_");
                    *text = format!("\\{extension} {text}");
                    .filter(|&(a0, a1)| !occurs(ts, a0, 0) && !occurs(ts, a1, 0));
                    .flatten()
                    .flatten()
                    .into_iter()
                    .is_none_or(|cap| out.len() + text.len() <= cap);
                    .min();
                    .output_cap
                    .then(|| ts.as_path_boundary(sys))
                    // in the kernel's syntax a dotted name (`Prim.Equiv`, a module's `M.f`) is read back through its head
                    // segment, which a binder so named would capture
                    0 | 1 | 2 => {
                    3 => {
                    4 => {
                    5 | 6 => {
                    7 => marks.push(n.mark()),
                    8 => {
                    _ => continue,
                    _ => {
                    body = b;
                    by_scanning.count(),
                    cur = body;
                    cur = body;
                    f(primed, k);
                    for i in (0..fs.len()).rev() {
                    for i in 0..args.len() {
                    got.push(k);
                    head => head_prec(head),
                    hides.resize(fs.len(), false);
                    if hides.get(i).is_none_or(|hides| *hides) {
                    if is_box {
                    if k > 0 {
                    if pushed > 0 {
                    if to.heads
                    if used {
                    label.bytes().all(|b| b.is_ascii_digit())
                    let (f, a) = ts.field(fs, i);
                    let (f, a) = ts.field(fs, i);
                    let (f, v) = ts.field(fs, i);
                    let (sort, x, body) = match ts.get(cur) {
                    let a = ts.field(fs, k).1;
                    let at = if k > 0 { Prec::Proj } else { Prec::App };
                    let cur = std::mem::replace(&mut self.names[i], old.clone());
                    let extension = self.items.natives().name(lit.ext).unwrap_or("native");
                    let label = ts.name_str(ts.field(fs, i).0);
                    let mut later = false;
                    let used = self.cut.get().is_none() && uses[k];
                    let x = self.fresh(names, x);
                    let x = self.fresh(names, x);
                    let x = self.fresh(names, x);
                    let x = self.fresh(names, x);
                    n += 1;
                    n.held_from(&b, nearer),
                    n.names
                    names.pop();
                    names.pop();
                    names.push("_".into());
                    names.push(x);
                    names.push(x);
                    names.push(x);
                    names.push(x);
                    names.push_label(ts.name_str(f));
                    None => out.push_str(&format!("<def #{}>", d.0)),
                    None => {
                    Ok(k) if k >= 3 && !digits.starts_with(['0', '+']) => k,
                    out.push(' ');
                    out.push(' ');
                    out.push(' ');
                    out.push(' ');
                    out.push(' ');
                    out.push('}');
                    out.push_str(" {");
                    out.push_str(" → ");
                    out.push_str(" ↦ ");
                    out.push_str(" ↦ ");
                    out.push_str(" ↦ ");
                    out.push_str(") → ");
                    out.push_str(", ");
                    out.push_str(&format!(" ({} : {sort})", self.q(&x)));
                    out.push_str(&format!("({} : ", self.q(&x)));
                    out.push_str(&format!("{} : ", self.label(&ts.name_str(f))));
                    out.push_str(&format!("{} = ", self.label(&ts.name_str(f))));
                    out.push_str(&self.marked(names, k + 1, 2, &names[k]));
                    out.push_str(&self.q(&x));
                    out.push_str(&self.q(&x));
                    out.push_str(if i == 0 { "" } else { "; " });
                    out.push_str(if i == 0 { "" } else { "; " });
                    out.push_str(if k == 0 { "" } else { " | " });
                    out.push_str(if k == 0 { "" } else { " × " });
                    out.push_str(if k == 4 { "" } else { " | " });
                    out.push_str(if k == first { "" } else { " | " });
                    out.push_str(if k > 0 { " " } else { "" });
                    out.push_str(text);
                    p < n.names.len(),
                    p.go(names, floor, f, head, out)
                    p.go(names, floor, u, Prec::Proj, out)
                    pushed += 1;
                    pushed += 1;
                    self.cut.set(Some(out.len()));
                    self.fixed_names(a, to);
                    self.fixed_names(ch.tm, to);
                    self.fixed_names(ts.arg(args, k), to);
                    self.fixed_names(ts.field(fs, i).1, to);
                    self.go(names, floor, a, Prec::App, out);
                    self.go(names, floor, a, Prec::Binder, out);
                    self.go(names, floor, a, Prec::Binder, out);
                    self.go(names, floor, a[k + 1], Prec::Binder, out);
                    self.go(names, floor, a[k], Prec::Binder, out);
                    self.go(names, floor, a[k], Prec::Binder, out);
                    self.go(names, floor, a[k], Prec::Binder, out);
                    self.go(names, floor, ch.tm, Prec::Proj, out);
                    self.go(names, floor, e, Prec::Binder, out);
                    self.go(names, floor, part, at, out);
                    self.go(names, floor, r, Prec::Atom, out);
                    self.go(names, floor, ts.arg(args, k), Prec::Proj, out);
                    self.go(names, floor, v, Prec::Binder, out);
                    self.go(names, floor, x, Prec::Proj, out);
                    self.marked(names, floor, 1, &d.sorts[cd.sort as usize].name),
                    self.q(&cd.name)
                    self.release(&cur, Some(i));
                    self.take(&old, Some(i));
                    self.track(i, &old);
                    self.tube(names, floor, a[k + 1], out);
                    self.undo.push(Undo::Renamed(i, o));
                    self.untrack(i, &cur);
                    sfx.entry(b.to_string()).or_default().push(k);
                    sfx.remove(&k);
                    Some((a0, a1)) => {
                    Some(def) => out.push_str(&self.marked(names, floor, 1, &def.name)),
                    t,
                    Tm::ExtApp(_) => Prec::Atom,
                    to.names.push_new("*".into());
                    to.names.push_new(def.name.clone());
                    told = told.min(of_it.told.saturating_sub(binders));
                    ts,
                    used[under - 1 - k as usize] = true;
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
                    } else {
                    } else {
                    };
                "fresh({b}) after {what}; names {:?} reserved {:?}",
                "holed_from({nearer}) after {what}; names {:?}",
                "taken count of {b} after {what}"
                "Type {}",
                && decided[k].is_none()
                && k >= 3
                && let Ok(k) = rest.parse::<u64>()
                (entered.iter()).for_each(|it| _ = self.absent.remove(it));
                (self.holed).remove(among.expect("the position held the name"));
                )
                );
                );
                );
                );
                *c -= 1;
                *f = true;
                *f = true;
                .0
                .filter(|t| t.contains('◌'));
                .map(|t| &**t)
                .wrapping_add(1442695040888963407);
                .wrapping_mul(6364136223846793005)
                // (A binder that was taken for unused and is not written. That should not happen. `_` would mean something else: so `_@0`, which both
                // (a label is taken twice with nothing hidden: as a fixed name of the term, and here)
                // (a point constructor has its fields already: the parentheses end its application, also where it has none, `(zero) a`)
                // (a sort's bare name before a dot would be read with the label, as a constructor by its sort)
                // (every atom after `@` is a dimension, so an `@` that is applied further stands in parentheses)
                // (these tests push no label, and as a placeholder `_` hides nothing)
                // (what is not told of a child does not matter if the node binds all of it)
                // (whole or not at all, the mark too)
                // A → B when the codomain does not use the variable, else (x : A) → B
                // cannot be renamed (it is significant), so it hides whatever else is spelled so:
                // fields 0 … n-1 in order: the text format's `(a : A) × B × …`, a component
                // index k under `under` of the spine's binders is binder (under − 1 − k)
                // later component mentions it
                // Later field types refer to earlier fields by the field's own name, which
                // named (freshly — the kernel keeps no binder name for a field) exactly when a
                // readers refuse.)
                // the cap TYPE, as hcom writes its type here
                // what is then meant past it carries a mark ([`Printer::marked`]).
                // λ (i j : 𝕀) (φ : 𝔽). body — group consecutive binders of one sort
                // λx y z. body — collect nested binders
                0
                _ => out.push_str(&format!("#{}", i.0)), // unbound: show the raw index
                assert!(
                assert!(!n.contains(&fresh), "{fresh}");
                assert!(c > 0, "a zero multiplicity kept for {b} after {what}");
                assert_eq!(
                assert_eq!(
                assert_eq!(&*n.names[h], &**nm, "holder({nm}) after {what}");
                base.taken,
                base_taken = true;
                break;
                by_scanning.collect::<Vec<_>>(),
                check_names(&n, &rs, &what);
                continue;
                continue;
                continue;
                decided[k] = Some(n);
                end -= 1;
                entered.push((t, i));
                f(base, k);
                for &x in &a[..3] {
                for (k, &e) in a[4..].iter().enumerate() {
                for (k, part) in ts.arg_vec(args).into_iter().enumerate() {
                for _ in 0..c {
                for _ in 0..pushed {
                for _ in 0..pushed {
                for ch in children {
                for ch in ts.shape(t).expect("stage-2 form").1 {
                for i in 0..fs.len() {
                for i in 0..fs.len() {
                for i in 0..fs.len() {
                for i in 0..fs.len() {
                for k in (0..a.len()).step_by(2) {
                for k in (4..a.len()).step_by(2) {
                for k in (first..a.len()).step_by(step) {
                for k in 0..args.len() {
                for k in 0..args.len() {
                for k in 0..fs.len() {
                for r in dims {
                format!(
                free.extend(of_it.first.iter().filter_map(|i| i.checked_sub(binders)));
                free.push(j.0);
                fresh_by_scanning(&all, b.clone()),
                id
                if !(0..fs.len()).all(numbered) {
                if !args.is_empty() {
                if !b.is_empty() && k < COUNTED_BELOW {
                if !fits || written.is_err() {
                if !self.pi_binder_used(t) {
                if (k as usize) < under {
                if *c == 0 {
                if args.is_empty() =>
                if fits {
                if i > 0 {
                if let (true, Ok(text)) = (self.literals_marked, &mut written) {
                if let Some(def) = self.items.def(d) {
                if let Some(primed) = base.strip_suffix('\'').filter(|it| wants_a_prime(it)) {
                if log {
                if matches!(tm, Tm::LamP(..)) {
                if of_it.told.max(binders) < of_it.past {
                let (binders, a, sys) = ts.ext_parts(t).expect("guarded above");
                let (first, step) = (4, if is_box { 3 } else { 2 });
                let (head, dims) = ts.ext_app_parts(args);
                let (kw, children) = ts.shape(t).expect("cubical form");
                let (Ok(text) | Err(text)) = &written;
                let (uses, visited) = fields_used(
                let a = ts.arg_vec(args);
                let a = ts.arg_vec(args);
                let a = ts.arg_vec(args);
                let a = ts.arg_vec(args);
                let a_sorts_name = matches!(ts.get(u), Tm::DataTy(_, args) if args.is_empty());
                let among = self.holed.binary_search(&i);
                let among = self.holed.partition_point(|&p| p < i);
                let at_its_fields = matches!(ts.get(f), Tm::Con(..));
                let by_scanning =
                let digits = (rest.strip_prefix('\'').filter(|_| after_a_hole)).unwrap_or(rest);
                let fits = self
                let fresh = n.fresh("x".into());
                let head = match ts.get(f) {
                let id = self.bases.len() as u32;
                let is_box = matches!(tm, Tm::Box(_));
                let longest = [self.longest_text, self.output_cap]
                let lost = || format!("<def #{}>", d.0).into();
                let mut body = t;
                let mut cur = t;
                let mut cur = t;
                let mut hides = Vec::new();
                let mut n = 0;
                let mut pushed = 0;
                let mut pushed = 0;
                let mut written = literal(self.items.natives(), lit, longest);
                let n = scratch.fresh(self.terms.name_str(*x));
                let name = self.items.def(d).map_or_else(lost, |def| def.name.clone());
                let numbered = |i: usize| {
                let of_it = &self.known[&child];
                let path = (binders.len() == 1)
                let places = (free.first.iter()).map_while(|i| under.checked_sub(1 + *i as usize));
                let rs: Vec<Arc<str>> = reserved.iter().map(|(r, _)| r.clone()).collect();
                let what = format!("seed {seed} step {step}");
                let x = self.fresh(names, x);
                let x = self.fresh(names, x);
                let x = self.fresh(names, x);
                let x = self.fresh(names, x);
                level_atom(&self.level(&ts.get_level(l)))
                loop {
                mark(under, ts.field(fs, j).1);
                match digits.parse::<u64>() {
                match path {
                match rng.below(10) {
                match self.items.def(d) {
                met.resize(met.len() + binders as usize, false);
                met.truncate(met.len() - binders as usize);
                moved.push(o.clone());
                moved.push(self.names[i].clone());
                n.fresh(b.clone()),
                n.holed_from(nearer).collect::<Vec<_>>(),
                n.names
                n.names,
                n.push(fresh);
                names.pop();
                names.pop();
                names.pop();
                names.pop();
                names.pop();
                names.pop();
                names.push("*".into());
                names.push(x);
                names.push(x);
                names.push(x);
                names.push(x);
                names.truncate(names.len() - fs.len());
                names.truncate(names.len() - fs.len());
                names.truncate(names.len() - n);
                None => format!("α{}", a.0),
                out.extend(free.first.iter().filter_map(|i| i.checked_sub(under)));
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(')');
                out.push('.');
                out.push('[');
                out.push('[');
                out.push('[');
                out.push(']');
                out.push(']');
                out.push(']');
                out.push('{');
                out.push('}');
                out.push('}');
                out.push('λ');
                out.push('λ');
                out.push('⟨');
                out.push('⟫');
                out.push_str(" = ");
                out.push_str(" = ");
                out.push_str(" @");
                out.push_str(" [");
                out.push_str(" [");
                out.push_str(" in ");
                out.push_str(" ↦ ");
                out.push_str(" ∧ ");
                out.push_str(" ∨ ");
                out.push_str(" ⟨");
                out.push_str(". ");
                out.push_str(". ");
                out.push_str("] ");
                out.push_str("] ");
                out.push_str("]. ");
                out.push_str("coe ");
                out.push_str("elim ");
                out.push_str("fcoe ");
                out.push_str("hcom ");
                out.push_str("in_s ");
                out.push_str("out_s ");
                out.push_str("record {");
                out.push_str("Sub ");
                out.push_str("tcoe ");
                out.push_str("the ");
                out.push_str("λ [");
                out.push_str("⟩ ");
                out.push_str("⟩ ");
                out.push_str("⟪ExtBody ");
                out.push_str(&format!("({}. ", self.q(&x)));
                out.push_str(&format!("Ext {}. ", self.q(&x)));
                out.push_str(&format!("let {} : ", self.q(&x)));
                out.push_str(&format!("{}. ", self.q(&x)));
                out.push_str(&format!("Υ {}", self.q(&name)));
                out.push_str(&self.con_name(c, names, floor));
                out.push_str(&self.con_name(c, names, floor));
                out.push_str(&self.label(&ts.name_str(f)));
                out.push_str(&self.level(&self.terms.level_arg(args, i)));
                out.push_str(&self.marked(names, floor, 1, &self.record_name(r)));
                out.push_str(&self.marked(names, floor, 1, &self.sort_name(s)));
                out.push_str(&self.q(&self.sort_name(s)));
                out.push_str(if matches!(tm, Tm::Box(_)) {
                out.push_str(kw);
                past = j.0.saturating_add(1);
                past = past.max(of_it.past.saturating_sub(binders));
                places.for_each(|at| met[at] = true);
                Prec::App
                Prec::Atom
                reserved
                return true;
                return;
                return;
                scratch.push(n.clone());
                self.base_ids.insert(Arc::from(base), id);
                self.bases.push(Base::default());
                self.binder(names, floor, a[2], out);
                self.binder(names, floor, line, out);
                self.binder(names, floor, line, out);
                self.con_fixed_names(c, to);
                self.fixed_names(a, to);
                self.fixed_names(a, to);
                self.fixed_names(d, to);
                self.fixed_names(u, to);
                self.fixed_names(u, to);
                self.go(names, floor, a, Prec::And, out);
                self.go(names, floor, a, Prec::Atom, out);
                self.go(names, floor, a, Prec::Binder, out);
                self.go(names, floor, a, Prec::Or, out);
                self.go(names, floor, a, Prec::Proj, out);
                self.go(names, floor, a, Prec::Proj, out);
                self.go(names, floor, a, Prec::Proj, out);
                self.go(names, floor, a, Prec::Proj, out);
                self.go(names, floor, a, Prec::Proj, out);
                self.go(names, floor, a[0], Prec::Proj, out);
                self.go(names, floor, a[0], Prec::Proj, out);
                self.go(names, floor, a[1], Prec::Proj, out);
                self.go(names, floor, a[1], Prec::Proj, out);
                self.go(names, floor, a[2], Prec::Proj, out);
                self.go(names, floor, a[3], Prec::Proj, out);
                self.go(names, floor, a[3], Prec::Proj, out);
                self.go(names, floor, a[3], Prec::Proj, out);
                self.go(names, floor, b, Prec::And, out);
                self.go(names, floor, b, Prec::Binder, out);
                self.go(names, floor, b, Prec::Binder, out);
                self.go(names, floor, b, Prec::Eqn, out);
                self.go(names, floor, b, Prec::Proj, out);
                self.go(names, floor, body, Prec::Binder, out);
                self.go(names, floor, body, Prec::Binder, out);
                self.go(names, floor, body, Prec::Binder, out);
                self.go(names, floor, body, Prec::Binder, out);
                self.go(names, floor, cur, Prec::Binder, out);
                self.go(names, floor, cur, Prec::Binder, out);
                self.go(names, floor, d, Prec::Binder, out);
                self.go(names, floor, head, head_prec(ts.get(head)), out);
                self.go(names, floor, phi, Prec::Binder, out);
                self.go(names, floor, phi, Prec::Binder, out);
                self.go(names, floor, phi, Prec::Binder, out);
                self.go(names, floor, r, Prec::Proj, out);
                self.go(names, floor, r, Prec::Proj, out);
                self.go(names, floor, s, Prec::Atom, out);
                self.go(names, floor, s, Prec::Proj, out);
                self.go(names, floor, s, Prec::Proj, out);
                self.go(names, floor, u, Prec::Binder, out);
                self.go(names, floor, u, Prec::Binder, out);
                self.go(names, floor, u, Prec::Proj, out);
                self.go(names, floor, u, Prec::Proj, out);
                self.go(names, floor, u, Prec::Proj, out);
                self.go(names, floor, u, Prec::Proj, out);
                self.holed.insert(among, i);
                self.in_parentheses(a_sorts_name, out, |p, out| {
                self.in_parentheses(at_its_fields, out, |p, out| {
                self.level_args_suffix(args, out);
                self.level_args_suffix(args, out);
                self.level_args_suffix(args, out);
                self.level_args_suffix(args, out);
                self.met_one_again = true;
                self.nearest.insert(node, met[met.len() - 1]);
                self.walked.set(self.walked.get() + visited);
                Some(k) if k >= floor && names.can_be_meant(k) => {
                Some(k) if k >= floor => out.push_str(&format!("{}@0", self.q("_"))),
                Some(name) => name(a.0 - self.level_names.len() as u32),
                taken.get(&**b).copied().unwrap_or(0),
                to.names.push_new(d.sorts[cd.sort as usize].name.clone());
                ts.push_children_under(node, 0, &mut children);
                ts.push_children_under(t, i, &mut work);
                ts.push_children_under(t, under, &mut work);
                Undo::Renamed(i, old) => {
                Undo::Reserved(name) => self.release(&name, None),
                v.pop();
                v.retain(|&p| p != i);
                while let Tm::ExtLam(x, body) = ts.get(cur) {
                while let Tm::Lam(x, b) = ts.get(body) {
                work.extend(children.drain(..).map(|(it, binders)| (it, binders, false)));
                work.pop();
                work.push((node, binders, true));
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                });
                });
                });
                };
                };
            "" => {
            "'" => 1,
            "''" => 2,
            "a scope of {binders} binder(s) cannot print a term over its first {depth}"
            "metavariables are told of in the order in which they are made"
            "x".into()
            "«literal of native extension #{}, {} byte(s)»",
            "‹{} literal of {} bytes›",
            && b.taken > 0
            && j.0 >= under
            && let Some(v) = self.positions.get_mut(name)
            && out.len() >= cap
            (self.next() % (n as u64)) as usize
            )),
            );
            );
            );
            *self.bases[id as usize].suffixes.entry(k).or_default() += 1;
            *taken.entry(t.to_string()).or_default() += 1;
            .1
            .and_then(|d| d.sorts.get(s.sort as usize))
            .and_then(|d| Some((d, d.cons.get(c.con as usize)?)))
            .and_then(|d| Some((d, d.cons.get(c.con as usize)?)))
            .any(|ch| occurs(ts, ch.tm, i + u32::from(ch.binder.is_some()))),
            .chain((0..scope.len()).filter(|&k| !is_first[k] && !is_late[k]))
            .chain(late.iter().copied().filter(|&k| !is_first[k]));
            .copied()
            .data(c.data)
            .data(c.data)
            .data(s.data)
            .expect("stage-2 form")
            .filter(|level| ***level == *name);
            .get(name)
            .get(name)
            .is_some_and(|&id| self.bases[id as usize].taken > 0)
            .items
            .items
            .items
            .iter()
            .iter()
            .iter()
            .map_or(0, |&id| self.bases[id as usize].taken)
            .shape(t)
            // (`before` of those that were made before it stand for holes)
            // (a malformed chain — only a hand-built term — prints layer by layer)
            // (an index below `under` is bound by a binder that the walk has passed; one from `under + wanted` on is not wanted)
            // (one binder, faces i=0 and i=1 whose components do not mention it), else
            // (only a definition can stand here, so no local binder hides the name: it needs no `@k` mark)
            // (positions alone count, not reservations; past the end there are none)
            // (The first field of all stands under no binder of the chain, so nothing in it can mark one. Not walking it
            // ---- data types ----
            // ---- the cubical forms, in the textual core format's syntax (antt-text) ----
            // ---- the universe: V r A B e, vin r A B e u v, vproj r A B e t,
            // `Ext (i j. A) [φ ↦ u | …]` (the binders scoping over the faces too)
            // a bare binder outside its forms (not produced by the checker's messages)
            // A label keeps its spelling, and in the later fields' types it hides whatever else is spelled so. That can matter only if one of those types mentions
            // an extension application: `e @ r s`
            // an extension type: `Path A a₀ a₁` / `PathP (i. A) a₀ a₁` for exactly the path shape
            // bare, the right one binds one level tighter
            // both connectives parse left-nested: the left operand may be the same connective
            // box r s A [φ ↦ (z. B) u] a, cap r s A [φ ↦ i. B] t — prefix forms like coe/hcom ----
            // every label is a number, as in a product, nothing is looked for, and each counts.)
            // keeps `((… × C) × C) × C` linear: each level is a chain of one link, whose first field is the level below.)
            // something from outside the record type: else a binder `x` around `{x : ℕ; y : ℕ}` would be respelled for nothing. (Where
            // tcoe r s (z. X ps(z)) ⟨ē⟩ t
            // the cubical fragment: uniform shape (`λ [φ].` binds its proof as `*`, which cannot be renamed)
            0 => self.q(name).into_owned(),
            1 => format!("{base}'").into(),
            2 => format!("{base}''").into(),
            _ => self.go(names, floor, b, Prec::Atom, out),
            _ => self.go(names, floor, b, Prec::Binder, out),
            _ => {
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(got, want, "suffix multiset of {b} after {what}");
            assert_eq!(n.contains(&b), exact, "contains({b}) after {what}");
            base
            children.clear();
            continue;
            continue;
            continue;
            cur = b;
            cut: std::cell::Cell::new(None),
            depth <= binders,
            Err(before) => self.holes + m - before as u32,
            f(base, 1);
            f(base, 2);
            false => 0,
            for &(child, binders) in &children {
            for &p in ps {
            for (&k, &c) in &base.suffixes {
            for _ in 0..5 {
            for i in 0..args.len() {
            for k in free {
            for nearer in 0..=n.names.len() + 1 {
            for step in 0..200 {
            free.clear();
            free.dedup();
            free.sort_unstable();
            free: Default::default(),
            heads,
            held.insert(held.partition_point(|&p| p < i), i);
            held.len() - held.partition_point(|&p| p < nearer)
            held.remove(held.binary_search(&i).expect("the position held the name"));
            holes,
            if !rest.starts_with('0')
            if !untold {
            if b.is_empty() || k >= COUNTED_BELOW {
            if b.is_empty() || k >= COUNTED_BELOW {
            if binders > 0 {
            if done {
            if free.told >= free.past.min(under as u32) {
            if let Some(c) = sfx.get_mut(&k) {
            if let Some(f) = is_first.get_mut(k) {
            if let Some(f) = is_late.get_mut(k) {
            if let Some(h) = n.holder(nm) {
            if let Some(Some(x)) = scope.get(k)
            if let Tm::Var(j) = ts.get(node) {
            if name.contains(HOLE) {
            if name.contains(HOLE) {
            if next < COUNTED_BELOW {
            if self.absent.insert((t, i)) {
            if self.items.con_name_shared(c) {
            if self.known.contains_key(&node) {
            if self.names[i] != o {
            if ts.get(t) == Tm::Var(antt_terms::syntax::Ix(i)) {
            if under > 0 {
            if v.last() == Some(&i) {
            if work.len() > listed {
            items,
            k => format!("{base}{k}").into(),
            k => format!("{}@{k}", self.q(name)),
            k if wants_a_prime(base) => format!("{base}'{k}").into(),
            labels: None,
            labels: None,
            let (base, rest) = s.split_at(s.len() - j);
            let (free, visited) = self.free.borrow_mut().of(ts, sub, under as u32);
            let (mut told, mut past) = (u32::MAX, 0);
            let (under, free) = (met.len(), &self.known[&node]);
            let b: Arc<str> = Arc::from(*b);
            let base = &n.bases[id as usize];
            let by_scanning = (n.names.iter().skip(nearer))
            let cur = std::mem::replace(&mut self.names[i], new.clone());
            let exact = all.iter().any(|t| **t == *b);
            let first = free[..free.partition_point(|i| *i < told)].into();
            let found = Free { first, told, past };
            let free = &self.known[&t];
            let fresh = self.fresh(&taken, x);
            let from = nearer.min(self.names.len());
            let held = &mut self.bases[id as usize].held;
            let held = &mut self.bases[id as usize].held;
            let held = &self.bases[id as usize].held;
            let id = self.base_id(b);
            let id = self.base_id(b);
            let kept = out[start..].trim_end().len();
            let labels = &self.underscore_labels;
            let listed = work.len();
            let mut end = stopped.unwrap_or(usize::MAX).min(most).min(out.len());
            let mut got: Vec<u64> = Vec::new();
            let mut marks: Vec<usize> = Vec::new();
            let mut n = Names::default();
            let mut n = Names::default();
            let mut reserved: Vec<(Arc<str>, usize)> = Vec::new();
            let mut rng = Lcg(seed * 7919 + 1);
            let mut want = sfx.get(&**b).cloned().unwrap_or_default();
            let new = decide(self, i);
            let next = b.suffixes.last_key_value().map_or(1, |(&k, _)| k + 1);
            let o = std::mem::replace(&mut self.names[i], Arc::from("‹hidden›"));
            let sfx = &mut self.bases[id as usize].suffixes;
            let unmarked = (level.strip_prefix('«')).and_then(|it| it.strip_suffix('»'));
            let untold = free.told.max(under) < free.past.min(under.saturating_add(wanted));
            level_names: Vec::new(),
            levels_written: false,
            lit.bytes.len()
            lit.bytes.len()
            lit.ext.index(),
            literals_marked: false,
            longest_text: None,
            mark(d, a);
            match self.undo.pop().expect("longer than the mark") {
            memo.insert(node, used[d]);
            metas: Default::default(),
            n.push("x".into());
            n.push(Names::suffixed("x", highest + 1));
            n.push(Names::suffixed("x", highest));
            name = Self::suffixed(&name, next);
            names,
            names: items.name_writer(),
            Names::readings(t, &mut |b, k| {
            natives.name(lit.ext).unwrap_or("native"),
            new += 1;
            next = next.max(k + 1);
            None => format!("<con #{}.{}>", c.data.0, c.con),
            None => format!("<data #{}.{}>", s.data.0, s.sort),
            None => format!("<record #{}>", r.0),
            None => match self.spare_levels {
            None => self.q(name),
            None => {
            None if is_a_place(name) => name.into(),
            of_holes.last().is_none_or(|(last, _)| *last < m),
            of_holes: Default::default(),
            Ok(k) => of_holes[k].1,
            old.push((i, o));
            out.insert(j.0 - under);
            out.push(' ');
            out.push('(');
            out.push('(');
            out.push(')');
            out.push(')');
            out.push('}');
            out.push_str(" {");
            out.push_str(CUT_MARKER);
            out.truncate(end);
            out.truncate(start + kept);
            output_cap: None,
            pi_uses: Default::default(),
            return *answer;
            return false;
            return free.first.first() == Some(&0);
            return labels.len() - labels.partition_point(|&p| p < nearer);
            return self.names[from..].iter().filter(|n| &***n == name).count();
            return true;
            return true;
            return u;
            return;
            return;
            return;
            return;
            seen: Walked::default(),
            self.0 = self
            self.0 >> 33
            self.collect_fixed_names(t, &mut taken);
            self.cut.set(Some(out.len()));
            self.go(&mut taken, floor, t, Prec::Binder, out)
            self.known.insert(node, found);
            self.next() % 8 < p_per_8
            self.pop();
            self.positions.entry(name.clone()).or_default().push(i);
            self.push(name);
            self.release(&cur, Some(i));
            self.release(&o, Some(i));
            self.take("‹hidden›", Some(i));
            self.take(&new, Some(i));
            self.track(i, &new);
            self.underscore_labels.pop();
            self.underscore_labels.push(self.names.len());
            self.untrack(i, &cur);
            self.untrack(i, &o);
            self.walked.set(self.walked.get() + visited);
            Some(&id) => id,
            Some((_, cd)) => self.marked(names, floor, 1, &cd.name),
            Some((d, cd)) if self.items.con_name_shared(c) => {
            Some(n) => self.q(n).into_owned(),
            Some(n) if self.levels_written => n.to_string(),
            Some(rd) => rd.name.to_string(),
            Some(sd) => sd.name.to_string(),
            Some(write) => write(name),
            spare_levels: None,
            spine.push((cur, a));
            stack,
            stack_exhausted(self.stack);
            taken.push(d.unwrap_or_else(|| Arc::from("‹hidden›")));
            taken.push(fresh);
            taken.push(unmarked.map_or_else(|| Arc::clone(level), Arc::from));
            taken.push_new(r.clone());
            terms,
            times_uses: Default::default(),
            tm => {
            Tm::App(..) | Tm::Def(..) | Tm::The(..) | Tm::Type(_) | Tm::CofSym(_) => Prec::App,
            Tm::App(f, u) => {
            Tm::Bind(..) => self.binder(names, floor, t, out),
            Tm::Bind(x, body) => {
            Tm::Bind(x, body) => {
            Tm::Box(args) | Tm::Cap(args) => {
            Tm::Coe(r, s, line, u) => {
            Tm::CofAnd(..) => Prec::And,
            Tm::CofAnd(a, b) => {
            Tm::CofBot => out.push('⊥'),
            Tm::CofEq(..) => Prec::Eqn,
            Tm::CofEq(a, b) => {
            Tm::CofOr(..) => Prec::Or,
            Tm::CofOr(a, b) => {
            Tm::CofSym(d) => {
            Tm::CofTop => out.push('⊤'),
            Tm::CofType => out.push('𝔽'),
            Tm::Con(_, args) if args.is_empty() => Prec::Atom,
            Tm::Con(c, args) => {
            Tm::Con(c, args) => {
            Tm::DataTy(..) | Tm::Con(..) | Tm::Elim(..) | Tm::RecordTy(..) | Tm::PathCon(..) => {
            Tm::DataTy(s, _) | Tm::Elim(s, _) => to.names.push_new(self.sort_name(s).into()),
            Tm::DataTy(s, args) => {
            Tm::Def(_, args)
            Tm::Def(d, _) => {
            Tm::Def(d, args) => {
            Tm::Elim(s, args) => {
            Tm::Ext(..)
            Tm::Ext(..) => {
            Tm::Ext(x, b) if ts.ext_parts(t).is_none() => {
            Tm::ExtApp(args) => {
            Tm::ExtBody(a, s) => {
            Tm::ExtLam(..) => {
            Tm::FCoe(r, s, line, u) => {
            Tm::HCom(args) => {
            Tm::I0 => out.push('0'),
            Tm::I1 => out.push('1'),
            Tm::ILam(..) | Tm::CLam(..) => {
            Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) => Prec::Binder,
            Tm::InS(a) => {
            Tm::IType
            Tm::IType => out.push('𝕀'),
            Tm::Lam(..) => {
            Tm::Lam(..) | Tm::Let(..) | Tm::Pi(..) => Prec::Binder,
            Tm::Lam(_, b) | Tm::Proj(b, _) => self.fixed_names(b, to),
            Tm::LamP(phi, body) => {
            Tm::Let(_, a, d, u) => {
            Tm::Let(x, a, d, u) => {
            Tm::Lit(_) => Prec::Atom,
            Tm::Lit(_) => {}
            Tm::Lit(_) if self.literals_marked => Prec::App,
            Tm::Lit(l) => ts.with_lit(l, |lit| {
            Tm::Meta(m) => out.push_str(&self.metas.shown(m.0)),
            Tm::Meta(m) if m == antt_terms::quote::LEFT_OUT => out.push_str(&format!("?{}", m.0)),
            Tm::OutS(a) => {
            Tm::PathCon(c, _) => self.con_fixed_names(c, to),
            Tm::PathCon(c, args) => {
            Tm::Pi(x, a, b) => {
            Tm::Prf => out.push('*'),
            Tm::PrfType(phi) => {
            Tm::Proj(..) => Prec::Proj,
            Tm::Proj(u, f) => {
            Tm::Rec(fs) => {
            Tm::Rec(fs) => {
            Tm::RecordTy(r, _) => to.names.push_new(self.record_name(r).into()),
            Tm::RecordTy(r, args) => {
            Tm::RecTy(_) if times => Prec::Times,
            Tm::RecTy(fs) => {
            Tm::RecTy(fs) => {
            Tm::RecTy(fs) if times => {
            Tm::Spec(args) => {
            Tm::SubTy(a, phi, u) => {
            Tm::Sys(args) => {
            Tm::TCoe(args) => {
            Tm::The(a, u) => {
            Tm::The(a, u) | Tm::App(a, u) | Tm::Pi(_, a, u) => {
            Tm::Type(l) => out.push_str(&format!(
            Tm::V(..) | Tm::VIn(..) | Tm::VProj(..) => {
            Tm::Var(_) | Tm::RecTy(_) | Tm::Rec(_) | Tm::Meta(_) => Prec::Atom,
            Tm::Var(_) | Tm::Type(_) | Tm::Meta(_) => {}
            Tm::Var(i) => match names.len().checked_sub(1 + i.0 as usize) {
            to.names.push_new(cd.name.clone());
            told = (told.min(past)).min(free.get(Self::MOST).copied().unwrap_or(u32::MAX));
            true => names.held_from(name, nearer),
            ts.push_children_under(node, 0, &mut children);
            ts.push_children_under(t, i, &mut work);
            under += 1;
            used[under - 1 - i as usize] = true;
            visited += 1;
            walked: std::cell::Cell::new(0),
            want.sort_unstable();
            while !out.is_char_boundary(end) {
            work.extend((children.iter().map(|c| c.0)).filter(|c| !self.known.contains_key(c)));
            work.pop();
            {
            {
            {
            | Tm::Bind(..) => Prec::Atom,
            | Tm::Box(_)
            | Tm::Cap(_) => Prec::App,
            | Tm::Coe(..)
            | Tm::CofBot
            | Tm::CofTop
            | Tm::CofType
            | Tm::DataTy(_, args)
            | Tm::ExtApp(..)
            | Tm::ExtBody(..)
            | Tm::FCoe(..)
            | Tm::HCom(_)
            | Tm::I0
            | Tm::I1
            | Tm::InS(_)
            | Tm::OutS(..)
            | Tm::PathCon(_, args)
            | Tm::Prf
            | Tm::PrfType(_)
            | Tm::RecordTy(_, args)
            | Tm::Spec(_)
            | Tm::SubTy(..)
            | Tm::Sys(_)
            | Tm::TCoe(_)
            | Tm::V(..)
            | Tm::VIn(..)
            | Tm::VProj(..)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if seen.insert((t, under)) {
            } else if self.entered.insert(node) {
            } else {
            } else {
            }),
            });
            },
            },
        "a_b", "x◌", "x◌'", "x◌'3", "x_3", "x_",
        "x", "x'", "x''", "x3", "y", "n", "n'", "_", "x4", "f", "A", "x30", "x5", "◌+◌", "a_b",
        && positional(ts, fs)
        &*self.names[i] != "_" || self.underscore_labels.binary_search(&i).is_ok()
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self.names[i]
        &self.taken[self.floor.saturating_add(lvl)]
        (base.into_iter()).flat_map(|b| b.suffixes.iter().rev().map(|(&k, &c)| (k, c)))
        (out, visited)
        (self.known[&t].past, visited)
        (self.nearest.get(&t).copied()).unwrap_or_else(|| occurs(ts, t, 0))
        )),
        ));
        );
        );
        *taken = taken.saturating_sub(1);
        // (`go` compares the output's whole length with the cap: every print starts empty)
        // (a node is answered once its children are: it stays on the list until then)
        // (a print with no cap stops too, at a literal that is too long to be written: [`literal`])
        // (a printer with no view of the session's extensions, over a bare arena, can only say which extension and how many bytes)
        // (for each binder that the walk stands under, outermost first: whether its variable has been met)
        // (index i under `under` of the chain's binders is binder under − 1 − i)
        // (no identifier is `‹hidden›`, so the placeholder collides with nothing printed)
        // (pushed names are not tracked; placed ones are: every tracked position is checked above
        // (renames since this push may concern this very position: undo them first)
        // (the kernel's test binaries compile this file too: once, in its own crate, is enough)
        // (the outermost domain is under none of the spine's binders: nothing in it can mark one,
        // `fresh` does not mind), then take them in positional order, which printing needs
        // `Type x` reads as capture, so they are avoided too
        // a capped display: past the cap nothing more is printed (or visited); `capped` cuts
        // add that every binder's decided name IS tracked)
        // cannot be renamed, so binders get out of their way). Enclosing binders are avoided as we go.
        // decide the names in priority order against a scratch copy (pushed in that order, which
        // every definition `t` mentions, every record field name in `t`, and the `*` of a `λ [φ].` (they
        // level parameters live in their own namespace, but a binder printed as `x` under
        // linear too: each level is a spine of one whose only domain is the level below)
        // Names a binder must not take, or a reference to it would read as something else:
        // so it is not walked — which keeps a Π nested in DOMAIN position, `((… → C) → C) → C`,
        // The list must stay sorted, because `of` searches it by halving.
        // the names that moved, old and new (for the caller to follow where they read)
        // the printer has no store in hand; a task's printing follows its own counted steps
        // the spine: t = Π x₀:A₀. Π x₁:A₁. … . R — Aₖ under k of its binders, R under all n
        // the text where this first happened and appends the marker
        // to hold its name, and a holder, where there is one, holds it — the scope checks below
        1 => format!("{base}'").into(),
        2 => format!("{base}''").into(),
        _ => Err(format!(
        _ => Prec::App,
        _ => ts
        assert!(
        assert!(
        assert!(!n.can_be_meant(4));
        assert_eq!(held(&n), [0; 6]);
        assert_eq!(held(&n), [1, 1, 0, 0, 0, 0]);
        assert_eq!(held(&n), [2, 2, 1, 1, 1, 0]);
        assert_eq!(meant, [false, true, false, true, true]);
        assert_eq!(n.marks.len(), n.names.len(), "a mark per name after {what}");
        bytes: 0,
        chain.push((end, fs));
        clear: &[usize],
        debug_assert!(start == 0 || self.output_cap.is_none());
        end = ts.field(fs, fs.len() - 1).1;
        f(out);
        false
        false => as_it_is(name),
        false => name.into(),
        first += fs.len() - 1;
        first: &[usize],
        Fixed {
        fn below(&mut self, n: usize) -> usize {
        fn coin(&mut self, p_per_8: u64) -> bool {
        fn next(&mut self) -> u64 {
        for &i in clear {
        for &i in order {
        for &k in first {
        for &k in late {
        for &t in terms {
        for &x in scope {
        for (b, &id) in &n.base_ids {
        for (d, &(_, a)) in spine.iter().enumerate().skip(1) {
        for (d, &(node, _)) in spine.iter().enumerate() {
        for (i, o) in old {
        for (name, ps) in &n.positions {
        for b in HINTS.iter().chain(["z", "x6", "‹hidden›"].iter()) {
        for d in decided {
        for highest in [COUNTED_BELOW - 1, u64::MAX - 1] {
        for i in free.into_iter().take_while(|&i| (i as usize) < under) {
        for j in 0..fs.len() - 1 {
        for j in 1..=digits.min(20) {
        for k in order {
        for level in levels {
        for nearer in 0..=n.names.len() + 1 {
        for nm in n.names.iter() {
        for r in reserved {
        for seed in 0..300u64 {
        for t in &all {
        format!("({s})")
        format!("?{}", self.of(m))
        heads: bool,
        held > 0 && held == self.count_of(name) as usize
        if !args.is_empty() {
        if !matches!(ts.get(t), Tm::Pi(..)) {
        if !seen.insert((t, under)) {
        if !seen.insert((t, under)) {
        if !self.contains(&name) {
        if !Self::tracked(name) {
        if !to.seen.insert((t, 0)) {
        if &*name == "_" {
        if base.is_empty() || &*base == "_" {
        if env!("CARGO_PKG_NAME") != "antt-text" {
        if found(ts.get(t)) {
        if free.told > 0 || free.past == 0 {
        if k < COUNTED_BELOW {
        if let Some(&u) = self.pi_uses.borrow().get(&t) {
        if let Some((d, cd)) = self
        if let Some(answer) = self.nearest.get(&t) {
        if let Some(base) = s.strip_suffix("''") {
        if let Some(base) = s.strip_suffix('\'') {
        if let Some(cap) = self.output_cap
        if let Some(i) = at.filter(|_| Self::tracked(name)) {
        if let Some(i) = at.filter(|_| Self::tracked(name)) {
        if let Tm::Var(j) = ts.get(t)
        if name == "_" {
        if paren {
        if paren {
        if seen.insert((t, i)) {
        if self.cut.get().is_some() {
        if self.stack.exhausted() {
        if self.underscore_labels.last() == Some(&self.names.len()) {
        if Self::tracked(name)
        if Self::tracked(name) {
        if stopped.is_some() || out.len() > most {
        if ts.get(t) == Tm::Var(antt_terms::syntax::Ix(i)) {
        if wanted {
        if wanted {
        items: antt_terms::published::Items<'g>,
        k => format!("{base}{k}").into(),
        k if after_a_hole => format!("{base}'{k}").into(),
        known.insert(node, of_the_link.into());
        l.show_with(&|a| match self.level_names.get(a.0 as usize) {
        labels: &mut Names,
        late: &[usize],
        let (free, more) = free.of(ts, sub, under as u32);
        let (mut children, mut free) = (Vec::new(), Vec::new());
        let (mut new, mut work) = (0u64, vec![t]);
        let (mut work, mut children) = (vec![(t, 1, false)], Vec::new());
        let (mut work, mut entered) = (vec![(t, i)], Vec::new());
        let all = all_taken(n, reserved);
        let base = self.base_ids.get(base).map(|&id| &self.bases[id as usize]);
        let binders = scope.depth();
        let digits = s.len() - s.trim_end_matches(|c: char| c.is_ascii_digit()).len();
        let floor = taken.len();
        let floor = taken.len();
        let free = &self.known[&t];
        let from = self.holed.partition_point(|&p| p < nearer);
        let held = held.count();
        let held = self.names[..levels]
        let held = |n: &Names| (0..=5).map(|k| n.held_from("_", k)).collect::<Vec<_>>();
        let id = self.base_id(name);
        let id = self.base_id(name);
        let k = match names.count_of(name) > alone {
        let k = match rest {
        let mark = *self.marks.last().expect("a mark per name");
        let meant: Vec<bool> = (0..5).map(|k| n.can_be_meant(k)).collect();
        let most = self.output_cap.map_or(usize::MAX, |cap| start + cap);
        let mut cur = t;
        let mut decided: Vec<Option<Arc<str>>> = vec![None; scope.len()];
        let mut is_first = vec![false; scope.len()];
        let mut is_late = vec![false; scope.len()];
        let mut mark = |under: usize, sub: TmId| {
        let mut memo = self.pi_uses.borrow_mut();
        let mut met = Vec::new();
        let mut moved: Vec<Arc<str>> = Vec::new();
        let mut n = Names::default();
        let mut name = Self::base_of(base);
        let mut of_holes = self.of_holes.write().unwrap_or_else(|e| e.into_inner());
        let mut of_the_link = used[first..first + fs.len() - 1].to_vec();
        let mut old: Vec<(usize, Arc<str>)> = Vec::with_capacity(clear.len());
        let mut out = std::collections::BTreeSet::new();
        let mut out = String::new();
        let mut out = String::new();
        let mut scratch = taken.clone();
        let mut seen = Walked::default();
        let mut sfx: HashMap<String, Vec<u64>> = HashMap::new();
        let mut spine: Vec<(TmId, TmId)> = Vec::new(); // (node, domain)
        let mut taken = Names::default();
        let mut taken = Names::of_levels(&self.level_names);
        let mut taken = Names::of_levels(&self.level_names);
        let mut taken = scope.taken.clone();
        let mut taken: HashMap<String, u32> = HashMap::new();
        let mut to = Fixed::listing(out, heads);
        let mut used = vec![false; n];
        let mut v: Vec<Arc<str>> = n.names.clone();
        let mut visited = self.learn(ts, t);
        let mut work: Vec<(TmId, u32)> = vec![(t, 0)];
        let n = spine.len();
        let name = self.names.pop().expect("pop of an empty name scope");
        let now = self.undo.len();
        let of_holes = self.of_holes.read().unwrap_or_else(|e| e.into_inner());
        let old = std::mem::replace(&mut self.names[i], new.clone());
        let order = first
        let paren = prec < ctx;
        let prec = match tm {
        let Some(rest) = n.strip_prefix(&*base) else {
        let start = out.len();
        let stopped = self.cut.take();
        let taken = &mut self.bases[id as usize].taken;
        let times = matches!(tm, Tm::RecTy(fs) if positional(ts, fs));
        let tm = ts.get(t);
        let ts = self.terms;
        let ts = self.terms;
        let ts = self.terms;
        let ts = self.terms;
        let ts = self.terms;
        let visited = 1 + self.learn(ts, t);
        limit: stack.bytes() as u64,
        log: bool,
        mark(n, cur);
        match k {
        match next {
        match of_holes.binary_search_by_key(&m, |(id, _)| *id) {
        match self
        match self
        match self.base_ids.get(base) {
        match self.items.record(r) {
        match self.labels {
        match tm {
        match ts.get(b) {
        match ts.get(b) {
        match ts.get(t) {
        MetaNumbers {
        moved
        mut decide: impl FnMut(&Names, usize) -> Arc<str>,
        n.pop();
        n.push("_".into());
        n.push("_".into());
        n.push("_".into());
        n.push_label("_".into());
        n.push_label("_".into());
        n.push_label("x".into());
        n.truncate(1);
        name
        name != "_" && name != "‹hidden›"
        new
        of_holes.push((m, number));
        of_the_link.push(false);
        order: &[usize],
        out
        out
        out: &mut Names,
        out: &mut String,
        print(self, out);
        print: impl FnOnce(&Self, &mut String),
        Printer {
        Printer::new(g.terms(), g.items(), stack)
        reserved: &[Arc<str>],
        resource: antt_terms::store::Resource::Stack,
        return (used.clone(), 0);
        return base;
        return fresh_by_scanning(taken, Names::suffixed(&base, next));
        return Ok(format!(
        s.to_string()
        Scope { taken, floor }
        scope: &[Option<Name>],
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self.base_ids
        self.base_ids
        self.base_ids.get(name).map_or(0, |&id| {
        self.bases[id as usize].taken += 1;
        self.capped(&mut out, |out| self.go(taken, floor, t, Prec::Binder, out));
        self.capped(&mut out, |out| {
        self.collect_fixed_names(t, &mut taken);
        self.cut.set(None);
        self.fixed_names(t, &mut Fixed::listing(out, true));
        self.fixed_names(t, &mut to);
        self.holed[from..].iter().map(|&p| &*self.names[p])
        self.labels = Some(write);
        self.learn(ts, t);
        self.level_names = names;
        self.level_names = texts;
        self.levels_written = false;
        self.levels_written = true;
        self.literals_marked = true;
        self.longest_text = Some(bytes);
        self.marks.fill(now);
        self.marks.pop();
        self.marks.push(self.undo.len());
        self.metas = metas;
        self.names = Some(write);
        self.names.is_empty()
        self.names.len()
        self.names.push(name);
        self.names.unwrap_or(as_it_is)(name)
        self.output_cap = Some(bytes);
        self.positions.get(name).and_then(|v| v.last().copied())
        self.probe_stack();
        self.probe_stack();
        self.push(name);
        self.release(&name, Some(self.names.len()));
        self.release(&old, Some(i));
        self.release(name, None);
        self.rollback(mark);
        self.spare_levels = Some(name);
        self.take(&name, Some(self.names.len()));
        self.take(&new, Some(i));
        self.take(name, None);
        self.take(name, None);
        self.taken.len() - self.floor
        self.term_in_at(scope, scope.depth(), t)
        self.term_under(&mut taken, scope.floor, t)
        self.track(i, &new);
        self.undo.len()
        self.undo.push(Undo::Renamed(i, old));
        self.undo.push(Undo::Reserved(Arc::from(name)));
        self.untrack(i, &old);
        self.untrack(self.names.len(), &name);
        self.walked.get()
        Self::readings(name, &mut |b, k| {
        Self::readings(name, &mut |b, k| {
        Some(text) if !too_long(text.len()) => Ok(text),
        stack.check_thread();
        stack: antt_terms::StackBudget,
        steps: 0,
        t: TmId,
        t: TmId,
        taken
        taken.fresh(self.terms.name_str(x))
        taken.truncate(scope.floor + depth);
        terms: &'g Terms,
        terms: &[TmId],
        Tm::Con(_, args) => (0..args.len()).any(|k| occurs(ts, ts.arg(args, k), i)),
        Tm::Def(..)
        Tm::Lam(_, b) => occurs(ts, b, i + 1),
        Tm::Let(_, a, d, u) => occurs(ts, a, i) || occurs(ts, d, i) || occurs(ts, u, i + 1),
        Tm::Pi(_, a, b) => occurs(ts, a, i) || occurs(ts, b, i + 1),
        Tm::Proj(u, _) => occurs(ts, u, i),
        Tm::Rec(fs) => (0..fs.len()).any(|k| occurs(ts, ts.field(fs, k).1, i)),
        Tm::RecTy(fs) => (0..fs.len()).any(|k| occurs(ts, ts.field(fs, k).1, i + k as u32)),
        Tm::The(a, u) | Tm::App(a, u) => occurs(ts, a, i) || occurs(ts, u, i),
        Tm::Type(_) | Tm::Ext(..) => Prec::Atom,
        Tm::Var(j) => j.0 == i,
        to.labels = Some(labels);
        true => format!("\"{name}\"").into(),
        true => name.into(),
        ts.push_children_under(t, under, &mut work);
        ts.push_children_under(t, under, &mut work);
        ts: &Terms,
        used[0]
        v
        v.extend(reserved.iter().cloned());
        visited += 1;
        visited += more;
        wanted: bool,
        wanted: u32,
        while let (Some((node, binders, done)), false) = (work.pop(), self.met_one_again) {
        while let Some(&node) = work.last() {
        while let Some((t, i)) = work.pop() {
        while let Some((t, under)) = work.pop() {
        while let Some(b) = self.base_ids.get(&name).map(|&id| &self.bases[id as usize])
        while let Tm::Pi(_, a, b) = ts.get(cur) {
        while self.names.len() > len {
        while self.undo.len() > mark {
        {
        {
        {
        {
        {
        {
        {
        | Tm::DataTy(..)
        | Tm::Elim(..)
        | Tm::Lit(_) => false,
        | Tm::Meta(_)
        | Tm::PathCon(..)
        | Tm::RecordTy(..)
        | Tm::Type(_)
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        });
        });
        });
        };
        };
        };
        };
        };
    #[allow(dead_code)] // (the kernel's unit tests call it)
    #[cfg(test)]
    #[cfg(test)]
    #[inline(always)]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[test]
    #[test]
    #[test]
    (known[&t].clone(), visited)
    (out, visited)
    ) -> (std::collections::BTreeSet<u32>, u64) {
    ) -> Printer<'g> {
    ) -> Scope {
    ) -> Vec<Arc<str>> {
    ) {
    ) {
    // from text) is not field `1`, and printing it as × would re-parse to a different name
    // The chain's binders, numbered from the top: every field of a link but its last, which no field of that link can mention.
    // the exact strings: a field named `01` or `+1` (reachable through the API, the latter even
    //! A randomized check: `Names`' undo discipline against a
    //! scanning oracle. (`LiveScope`'s are with it, in `antt-elab`.)
    ///
    ///
    ///
    /// # Panics
    /// # Panics
    /// ([`antt_terms::StackBudget::check_thread`]).
    /// ([`fields_used`])
    /// ([`Printer::collect_fixed_names`]) of all of `terms`; a `None` entry is a binder none of `terms`
    /// ([`Printer::collect_fixed_names`]), every label and `*` among them; entered more than once, they cost that search.
    /// ([`Printer::with_written_levels`])
    /// (`antt nf` of a core file, `antt print`, a front end's messages where it sets none).
    /// (`Copier::naming_the_levels_past_those`). Without it such a parameter is `α` and its position.
    /// (`store::catch_resource_limit`). With [`antt_terms::StackBudget::UNLIMITED`] nothing is probed and
    /// [`CUT_MARKER`]: the bound holds by construction, whatever the unwinding printer appended.
    /// [`fields_used`], [`Self::fixed_names`]'s look at each field) have visited in all: the same on any machine, so the tests that hold those passes linear read it.
    /// [`FreeIndices::past`]
    /// [`FreeIndices`], is a worklist and takes no stack.)
    /// [`Names::push`] of a label of a record type, or of a declared record's field. In core text it binds whatever its spelling, so a label `_` hides what else is
    /// [`Names::reassign`]) are ever looked up by [`Names::holder`].
    /// [`Printer::collect_fixed_names`] with the labels of record types listed apart, each once. With `heads` unset, without the first segments of the definitions' dotted
    /// [`Printer::for_texts_of_at_most`]
    /// [`Printer::marking_literals`]
    /// [`Printer::naming_the_levels_past_those`]
    /// [`Printer::new`] over everything a [`antt_terms::Globals`] has admitted. `stack` is the printing
    /// [`Printer::numbering_the_metavariables`]
    /// [`Printer::with_level_names`] with texts to be written as they stand, not names to be put
    /// [`Printer::writing_labels`]
    /// [`Printer::writing_names`]; `None`: [`as_it_is`]
    /// `(i. body)` for a `Bind` node (a line of `coe`).
    /// `_` becomes `x`.
    /// `A × B`, the positional record type: tighter than `→`, looser than everything else
    /// `A → B`) — decided for a whole Π spine in one pass from whichever of its nodes is asked
    /// `alone` is how often the spelling is taken with nothing hiding it, when each fixed name of the term is
    /// `base'`, `base''`, then `base3`, `base4`, … (after a hole `base'3`: [`Names::suffixed`]) — one past the highest suffix that is counted on
    /// `base` with the suffix `next` (1 or more), as [`Names::fresh`] writes it. After a hole the suffix is an atom by itself, and a numeral is no atom of a name:
    /// `decide` gives it against the table as it then stands. Only the positions whose name
    /// `i. body` for an hcom tube (inside the brackets, no parentheses).
    /// `name` as this printer writes it ([`Printer::writing_names`]).
    /// `x◌3` is no name. So there it is `x◌'3`, and after a number `0'3`.
    /// `λ [φ].`, each once. A shared node is gone through once.
    /// `‹hidden›` are not tracked)
    /// A constructor's printed name: bare, or by its sort — `X.c` — when another declaration in
    /// A field's name as this printer writes it where the field is declared, given or projected.
    /// A fresh name is free also beside the greatest suffixes.
    /// A label `_` is counted by a mark and can be meant. The placeholder `_`, of a binder that is not written, is neither. A pop forgets the label.
    /// A name for binder hint `base` that nothing taken uses: `base` itself if free, else
    /// A name for binder hint `x` that nothing in `taken` uses ([`Names::fresh`]).
    /// a name taken with no position ([`Names::reserve`])
    /// A point to roll reservations and renames back to ([`Names::rollback`]); valid until a
    /// A printer that probes `stack`, the budget of the thread that prints. A term too deep for it
    /// After a hole or a number a decimal suffix has a prime before it, so `x◌'3` is suffix 3 of `x◌` as well as of `x◌'` ([`Names::suffixed`]).
    /// and hides nothing; a label `_` hides as any label does ([`Names::held_from`]).
    /// any string for a name; which names a format can spell bare, and how it spells the rest, is
    /// application, `the`, `Type ℓ`, and `c {ℓ̄}` (which reads like an application)
    /// As `Tables::probe_stack`, for the printer's two term-deep recursions: the per-item
    /// asked for each operator that is written and each binder that is named, so it must be cheap.
    /// batch keeps its names when binders above are popped). O(names).
    /// be cut. A kernel refusal's terms are printed under one too ([`SHOWN_BYTES`]). `None`: print everything
    /// binder may take besides the fixed names of `terms`. Print with [`Printer::term_in`].
    /// binder takes the prime); the rest follow outermost first, and those in `late` after all
    /// binders or arguments is written without re-entering [`Printer::go`]), the text is cut back
    /// cap their text anyway (a goal, a hover), so that a huge type is not printed whole only to
    /// CHANGED are logged for undo (and only if `log`) — re-deciding a thousand namesakes of
    /// constructor that is applied further, and a sort's name that is projected from (docs/listing.md, "What a name means in core text").
    /// context — a goal and the types of its context — name each binder alike: every `Some`
    /// Count `name` in, at the position `at` if it has one: its own base taken once more, and each of its readings'
    /// Definition names referenced in `t`, field names of record types in `t`, and `*` if `t` holds a
    /// denotes this constructor again (`docs/kernel/signatures.md`, "Names").
    /// Display names for `scope` (outermost first), settled once so that several terms over one
    /// domain, and the final codomain, is walked once ([`FreeIndices`]) and every free index
    /// either (a global the printed term mentions, say) — until rolled back past this point or
    /// entered once (a global: that entry; a label: that and its own place). Only above that is it asked which
    /// escaping of the format this printer's text is meant to be read back by. The kernel takes
    /// every base met so far (a taken name, or a name read as base + suffix), interned
    /// every free index below this is in `first`; at most `past`
    /// every other binder's name the same whether or not they are). `reserved` are names no
    /// Every way a later `fresh` could read `s` as base + suffix — primes, or a decimal suffix
    /// figure).
    /// Fills in `known` for `t` and all that it holds. Returns how many nodes had no entry yet.
    /// first ([`Printer::pi_binder_used`]), since asking `occurs` at each binder walks the rest
    /// first (so none stands in another's way), then each position in `order` takes the name
    /// For a text that has `holes` holes, none of which has a metavariable yet.
    /// format's grammar: cof ::= conj (∨ conj)*, conj ::= eqn (∧ eqn)*)
    /// fresh; afterward, if the print stopped or the text outgrew the cap anyway (a run of
    /// Give position `i` (0-based over ALL names, floor included) the name `new` instead of the
    /// has its old name again. For a binder whose display name an inner binder takes over.
    /// hidden name carries a mark, `c@k`: pass over the `k` ≥ 1 names from position `nearer` on that are spelled
    /// hint made fresh against the names settled before it and against the fixed names
    /// How a use of `name` is written. A bare name means the nearest binding of its spelling. Some names cannot be
    /// How many binders the scope names.
    /// How many free indices are kept for a node. At least one: a variable's own index is read nowhere else.
    /// how many holes the text has
    /// How many of the positions from `nearer` on hold exactly `name`: a search in the few positions that do, not a look
    /// How many term nodes this printer's passes over Π spines, tuple chains and labeled record types ([`Self::pi_binder_used`],
    /// How many times `name` itself is taken (positions, reservations).
    /// If `depth` is more than the scope's.
    /// In every build, on a budget that was measured on another thread
    /// innermost first, so that THEY keep their names as written and a shadowed or unwritable
    /// its lowest free indices, ascending: at most [`FreeIndices::MOST`]
    /// itself ([`Names::unreserve_quiet`]); rollbacks and pops leave it alone.
    /// level's name, where the written form differs from the name, gets no prime (looks only:
    /// levels have a namespace of their own).
    /// like it (docs/listing.md, "What a name means in core text"). `_` as a rule stands for a binder that is not written,
    /// Make everything logged so far permanent with respect to POPS: every name's mark moves to
    /// mentions, which takes no name (a reference to it would print as `‹hidden›`). The
    /// Name a level parameter past the end of the names as `name` says, which is told how far past it stands: 0 for the first
    /// name pushed before it is popped.
    /// names — the printer's binders, a scope's level parameters — and the placeholders `_` and
    /// names: for the surface language, where a whole name is written behind `package.` under a variable that is spelled like its first segment. A binder of `t` keeps off a label as off the rest. A variable of `t`'s context does not: it has its name already.
    /// needs its parentheses
    /// No node is entered twice: once a walk meets one again, what is left is answered by [`occurs`].
    /// nodes that those passes have visited so far (the tests read it: `nodes_walked`)
    /// nothing unwinds, and a term deeper than the thread's stack overflows it, which aborts the
    /// now, so popping a name undoes only what came after this point (a scope settled in one
    /// of the spine each time (quadratic: a 100,000-arrow type took 48 s to print a goal). A
    /// of them (binders named only because something mentions them: settling them last keeps
    /// old and new.
    /// one it has, undoably: rolled back — or popped past the innermost name at the time — it
    /// One more than the largest of `t`'s free de Bruijn indices, or 0 if it is closed; and how many nodes this call visited.
    /// or this panics).
    /// other than the one that its tasks ran on.
    /// paired with a [`Names::pop`] — a caller cannot tell whether it pushed.
    /// per `Pi` node met: whether its codomain mentions its variable (`(x : A) → B` rather than
    /// per name in `names`: `undo.len()` before it was pushed
    /// per positional record type met: which of its fields a later field's type mentions, decided for a whole chain of pairs in one pass
    /// position `i` held this name before [`Names::rename`]
    /// positions hold it. This is safe because whoever began the print has entered the term's fixed names
    /// positions in `first` are settled first, in that order (the binders the reader can write,
    /// Print `t` in a scope settled by [`Printer::scope`]. Copies the scope's names (O(depth));
    /// Print `t` in a scope whose variables (outermost first) have the given name hints.
    /// Print `t` under the names `taken`, of which those from position `floor` on are its
    /// Print `t`, a term over the first `depth` binders of `scope` only (one kept from a
    /// Print a metavariable as `metas` shows it ([`crate::copy::Copier::numbering_the_metavariables`]).
    /// Print level parameters by these names (position `i` ↦ `names[i]`).
    /// Print one term into `out` through `f` under the output cap, if any. The cut state starts
    /// printed term and trims the text there)
    /// printer holds these node ids, and borrows the arena they are of.
    /// Printing recurses as deep as the term, and probes this budget like the kernel's other
    /// process. (The used-binder decision on Π codomains, `pi_binder_used` over
    /// projection: binds tighter than application, so `f x.g` is `f (x.g)` and `(f x).g`
    /// pushed one).
    /// pushed).
    /// pushes and pops a name per binder it passes, and only names PLACED ([`Names::rename`],
    /// Re-decide a group of positions together: every position in `clear` gives its name up
    /// recursions (`stack.rs`): see [`Printer::new`].
    /// Release back to `len` names.
    /// Release the innermost name (and undo every reservation and rename made since it was
    /// renamed (a label, a declared field, the `*` of a `λ [φ].`), so one can hide another name, or a global. A
    /// replaced in place
    /// reserved; [`Printer::collect_fixed_names`]): fresh names and marks go by them.
    /// resource-limit unwind below the budget's floor (no store in hand here, hence no byte
    /// shallower point of the same context), by those binders' settled names.
    /// shows a level meta in a parameter's place: `?ℓ3` unsolved, `2` solved). Binders keep off
    /// sort, the sort's (a binder printed `ℕ` would capture `ℕ.zero`).
    /// spelled `_` (docs/listing.md, "What a name means in core text").
    /// spine of Π's starting at `t` the first time any node of it is asked, in one pass: each
    /// Stop after `bytes` bytes of output, ending the text with [`CUT_MARKER`] (see the field).
    /// Stop printing once the output holds this many bytes ([`Printer::with_output_cap`]): the
    /// suffixes in use once more (`fresh` never asks for the empty base, and a suffix from [`COUNTED_BELOW`] on is not counted).
    /// Take `name` (the innermost binder's, until popped). Not entered in `positions`: the printer
    /// Take `name` unless it already is (the fixed names: each once, in first-met order). Not
    /// Take `name` without a position and WITHOUT logging it: the caller keeps it in step
    /// Take `name` WITHOUT a position — no variable prints as it, but no binder may take it
    /// task's catch takes that unwind; a caller outside any task catches it around the print
    /// text ends there with [`CUT_MARKER`] and nothing beneath is visited — for displays that
    /// that base, so a nest of binders all hinted `x` prints `x x' x'' x3 x4 …`. An empty hint or
    /// that reaches a binder of the spine marks that binder used — where [`occurs`] per binder
    /// that spells a name otherwise there. Without this it is written as a name is, but for a number, `0`.
    /// The base [`Names::fresh`] works from for the hint `base`.
    /// the cofibration connectives, loosest first: ∨, then ∧, then an equation (the text
    /// The display name of the binder at de Bruijn LEVEL `lvl` (`lvl` below the scope's length,
    /// The enclosing definition's names for its level parameters, if known (else `α0, α1, …`).
    /// the extension's own syntax means something else: `"x"` is the name `x`, and `0` and `1` are the interval's ends. No name and no other term is
    /// the format's affair (the core text format's: `antt_text::names`).
    /// The innermost PLACED position displaying exactly `name` (a binder's decided name; not a
    /// the innermost positional name is popped.
    /// The metavariable `m` as it is shown: `?3`.
    /// The metavariable `m`, the last that was made, stands for the hole of this number.
    /// The metavariables that stand for a hole of the text, rising, each with the hole's number. (A hole that is elaborated twice has two.)
    /// The names a printed constructor takes from binders: its own and, when it is written by its
    /// The names that `levels` take, one position each. A level's name may come with its marks, `«in»`, and a binder's has none.
    /// the names that binders keep off
    /// The names with a hole at the positions from `nearer` on: all that can be an operator's, and so have parts. Few names are such. It is
    /// The number under which the metavariable `m` is shown.
    /// the positions holding each exact name PLACED by rename/reassign, innermost last (pushed
    /// the positions that hold a LABEL `_`, in order ([`Names::push_label`]). The placeholder `_`, of a binder that is not written, stands at none of them
    /// the positions that hold a name with a hole, in order ([`Names::holed_from`])
    /// The suffixes of `base` in use, highest first, each with how many taken names carry it.
    /// the surface elaborator, which prints many terms over one deep context, keeps them live.
    /// these texts as they keep off level names, compared as they stand: a binder that spells a
    /// Those of `t`'s free de Bruijn indices that are below `wanted` (others may be among them), and how many nodes this call visited.
    /// thread's budget, which need not be `g`'s: what a session admitted may be printed on a thread
    /// through all of them. Of `_` only the labels count: as a placeholder it hides nothing. (The positions of `‹hidden›` are not kept: the names are looked
    /// through the name-writer: for a caller not all of whose entries are names (the elaborator
    /// through.)
    /// to the cap — at most `cap` bytes of it, trailing space trimmed — and ends with
    /// Undo [`Names::reserve_quiet`].
    /// Undo [`Self::take`].
    /// Undo every reservation and rename made since `mark`.
    /// unwinds with the resource-limit payload instead of overflowing the stack. Inside a task the
    /// variables', by de Bruijn level. The caller has taken `t`'s fixed names too (below `floor`, or
    /// variables, plain references, bracketed forms
    /// view has a constructor so named ([`antt_terms::published::Items::con_name_shared`]), so that the text
    /// walked the rest of the spine each time. Linear in the spine's size.
    /// What `print` writes, in parentheses if `wanted`. For the two forms whose parentheses the readers of core text go by and no precedence gives: a point
    /// what the passes behind `pi_uses`, `times_uses` and [`Self::fixed_names`] remember of nodes' free indices
    /// what the walks of [`Self::mentions_the_nearest`] have found, the nodes that they entered, and whether one came to such a node again
    /// what to restore, oldest first: a name reserved without a position, a positional name
    /// where in the output a capped print stopped, if it has ([`Printer::capped`] resets it per
    /// where the labels of record types are listed, if not among `names` ([`Printer::collect_fixed_names_and_labels`])
    /// whether `level_names` are texts to be written as they stand
    /// Whether `name` is taken by levels, the first `levels` names, and by nothing else. A variable that a text writes so keeps the name: levels are read apart from terms.
    /// Whether `name` itself is taken.
    /// Whether a text can mean the name at position `i`: not the placeholder `_` of a binder that is not written.
    /// Whether index 0 occurs in `t`. Where the kept indices do not tell, one walk answers for `t` and for the binders below it, which are asked about next.
    /// Whether the `Pi` node `t`'s codomain mentions its bound variable. Decided for the whole
    /// whether the first segment of a definition's dotted name is listed too
    /// which two move costs two log entries, not two thousand. Returns the names that moved,
    /// Whoever shows this printer's texts shows none of more than `bytes` bytes, in any of their displays. So a native literal that is longer than that is not
    /// Write a field's name through `write` where the field is declared, given or projected, for a format
    /// Write a native literal as `\nat 5`: a backslash, its extension's name, and the literal as the extension writes it. For core text, where
    /// Write every name (a global's, a binder's, a field's, a level parameter's) through `write`: the
    /// written out: [`literal`]. It serves a print that has no cap of its own, whose text is cut later. Of this bound and the print's cap the lesser counts.
    /// written with a bare backslash (`docs/listing.md`, "Names"), so the literal can be taken for nothing else.
    /// λ, let, →
    /// ≥ 3 with no leading zero that fits u64 (so at most 20 digits): (base, suffix) pairs.
    ];
    absent: Walked,
    And,
    App,
    Atom,
    base.ends_with(HOLE) || base.bytes().all(|b| b.is_ascii_digit())
    base_ids: HashMap<Arc<str>, u32, antt_terms::store::FixedState>,
    bases: Vec<Base>,
    Binder,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::manual_range_patterns,
    clippy::needless_range_loop,
    clippy::type_complexity
    const HINTS: &[&str] = &[
    const MOST: usize = 32;
    cut: std::cell::Cell<Option<usize>>,
    entered: std::collections::HashSet<TmId, antt_terms::store::FixedState>,
    Eqn,
    false
    false
    first: Arc<[u32]>,
    floor: usize,
    fn a_fresh_name_is_free_beside_the_greatest_suffixes() {
    fn a_label_underscore_is_told_from_the_placeholder() {
    fn all_taken(n: &Names, reserved: &[Arc<str>]) -> Vec<Arc<str>> {
    fn base_id(&mut self, base: &str) -> u32 {
    fn binder(&self, names: &mut Names, floor: usize, b: TmId, out: &mut String) {
    fn capped(&self, out: &mut String, f: impl FnOnce(&mut String)) {
    fn check_names(n: &Names, reserved: &[Arc<str>], what: &str) {
    fn con_fixed_names(&self, c: antt_terms::syntax::ConRef, to: &mut Fixed<'_>) {
    fn con_name(&self, c: antt_terms::syntax::ConRef, names: &Names, floor: usize) -> String {
    fn fixed_names(&self, t: TmId, to: &mut Fixed<'_>) {
    fn fresh(&self, taken: &Names, x: Name) -> Arc<str> {
    fn go(&self, names: &mut Names, floor: usize, t: TmId, ctx: Prec, out: &mut String) {
    fn in_parentheses(
    fn index(&self, i: usize) -> &Arc<str> {
    fn label<'s>(&self, name: &'s str) -> std::borrow::Cow<'s, str> {
    fn learn(&mut self, ts: &Terms, t: TmId) -> u64 {
    fn level(&self, l: &antt_terms::level::Level) -> String {
    fn level_args_suffix(&self, args: antt_terms::syntax::LevelArgs, out: &mut String) {
    fn listing(names: &'o mut Names, heads: bool) -> Fixed<'o> {
    fn marked(&self, names: &Names, nearer: usize, alone: u32, name: &str) -> String {
    fn names_undo_discipline_random() {
    fn probe_stack(&self) {
    fn q<'s>(&self, name: &'s str) -> std::borrow::Cow<'s, str> {
    fn record_name(&self, r: antt_terms::syntax::RecordId) -> String {
    fn release(&mut self, name: &str, at: Option<usize>) {
    fn sort_name(&self, s: antt_terms::syntax::SortRef) -> String {
    fn take(&mut self, name: &str, at: Option<usize>) {
    fn track(&mut self, i: usize, name: &Arc<str>) {
    fn tracked(name: &str) -> bool {
    fn tube(&self, names: &mut Names, floor: usize, b: TmId, out: &mut String) {
    fn untrack(&mut self, i: usize, name: &str) {
    for &(_, fs) in &chain {
    for &(node, fs) in &chain {
    for n in taken {
    free: &mut FreeIndices,
    free: std::cell::RefCell<FreeIndices>,
    fs.len() >= 2 && (0..fs.len()).all(|k| *ts.name_str(ts.field(fs, k).0) == *k.to_string())
    heads: bool,
    held: Vec<usize>,
    holed: Vec<usize>,
    holes: u32,
    if !base_taken {
    if let Some(used) = known.get(&t) {
    if next == COUNTED_BELOW {
    if s.contains(' ') {
    impl Lcg {
    items: antt_terms::published::Items<'g>,
    known: &mut FieldsUsed,
    known: HashMap<TmId, Free, antt_terms::store::FixedState>,
    labels: Option<&'o mut Names>,
    labels: Option<NameWriter>,
    let (mut chain, mut end) = (Vec::new(), t);
    let after_a_hole = wants_a_prime(&base);
    let base = Names::base_of(base);
    let mut base_taken = false;
    let mut first = 0;
    let mut mark = |under: usize, sub: TmId| {
    let mut next = 1u64;
    let mut out = std::collections::BTreeSet::new();
    let mut seen = Walked::default();
    let mut seen = Walked::default();
    let mut seen = Walked::default();
    let mut under = 0;
    let mut used = vec![false; chain.iter().map(|(_, fs)| fs.len() - 1).sum()];
    let mut visited = 0;
    let mut visited = 0u64;
    let mut work: Vec<(TmId, u32)> = vec![(t, 0)];
    let mut work: Vec<(TmId, u32)> = vec![(t, 0)]; // (term, binders passed since t's context)
    let mut work: Vec<(TmId, u32)> = vec![(t, i)];
    let occurs = occurs_rec;
    let Some(scalar) = natives.scalar(lit.ext) else {
    let text = (!too_long(lit.bytes.len())).then(|| scalar.print(&lit.bytes));
    let too_long = |bytes: usize| longest.is_some_and(|longest| bytes > longest);
    level_names: Vec<Arc<str>>,
    levels_written: bool,
    lit: &antt_terms::syntax::Lit,
    literals_marked: bool,
    longest: Option<usize>,
    longest_text: Option<usize>,
    mark(under, end);
    marks: Vec<usize>,
    match !name.is_empty() && name.bytes().all(|b| b.is_ascii_digit()) {
    match head {
    match is_a_place(name) {
    match next {
    match text {
    match ts.get(t) {
    met_one_again: bool,
    metas: MetaNumbers,
    name.parse().is_ok_and(|k: u32| k.to_string() == name)
    names: &'o mut Names,
    names: Option<NameWriter>,
    names: Vec<Arc<str>>,
    natives: &antt_terms::native::NativeBindings,
    nearest: HashMap<TmId, bool, antt_terms::store::FixedState>,
    of_holes: std::sync::Arc<std::sync::RwLock<Vec<(u32, u32)>>>,
    Or,
    output_cap: Option<usize>,
    past: u32,
    pi_uses: std::cell::RefCell<HashMap<TmId, bool, antt_terms::store::FixedState>>,
    positions: HashMap<Arc<str>, Vec<usize>, antt_terms::store::FixedState>,
    Proj,
    pub fn ask(&mut self, ts: &Terms, t: TmId, i: u32) -> bool {
    pub fn base_of(base: Arc<str>) -> Arc<str> {
    pub fn can_be_meant(&self, i: usize) -> bool {
    pub fn collect_fixed_names(&self, t: TmId, out: &mut Names) {
    pub fn contains(&self, name: &str) -> bool {
    pub fn count_of(&self, name: &str) -> u32 {
    pub fn for_texts_of_at_most(mut self, bytes: usize) -> Printer<'g> {
    pub fn fresh(&self, base: Arc<str>) -> Arc<str> {
    pub fn held_by_a_level_alone(&self, levels: usize, name: &str) -> bool {
    pub fn held_from(&self, name: &str, nearer: usize) -> usize {
    pub fn holder(&self, name: &str) -> Option<usize> {
    pub fn holed_from(&self, nearer: usize) -> impl Iterator<Item = &str> {
    pub fn len(&self) -> usize {
    pub fn mark(&self) -> usize {
    pub fn marking_literals(mut self) -> Printer<'g> {
    pub fn name(&self, lvl: usize) -> &str {
    pub fn naming_the_levels_past_those(mut self, name: fn(u32) -> String) -> Printer<'g> {
    pub fn new(
    pub fn numbering_the_metavariables(mut self, metas: MetaNumbers) -> Printer<'g> {
    pub fn of(
    pub fn of(&self, m: u32) -> u32 {
    pub fn of(g: &'g antt_terms::Globals, stack: antt_terms::StackBudget) -> Printer<'g> {
    pub fn of_levels(levels: &[Arc<str>]) -> Names {
    pub fn over(holes: u32) -> MetaNumbers {
    pub fn pop(&mut self) {
    pub fn push(&mut self, name: Arc<str>) {
    pub fn push_label(&mut self, name: Arc<str>) {
    pub fn push_new(&mut self, name: Arc<str>) {
    pub fn readings(s: &str, f: &mut dyn FnMut(&str, u64)) {
    pub fn reassign(
    pub fn rename(&mut self, i: usize, new: Arc<str>) {
    pub fn reserve(&mut self, name: &str) {
    pub fn reserve_quiet(&mut self, name: &str) {
    pub fn rollback(&mut self, mark: usize) {
    pub fn scope(
    pub fn seal_marks(&mut self) {
    pub fn shown(&self, m: u32) -> String {
    pub fn stands_for_a_hole(&self, m: u32, number: u32) {
    pub fn suffixed(base: &str, next: u64) -> Arc<str> {
    pub fn suffixes_of(&self, base: &str) -> impl Iterator<Item = (u64, u32)> + '_ {
    pub fn term(&self, scope: &[Name], t: TmId) -> String {
    pub fn term_in(&self, scope: &Scope, t: TmId) -> String {
    pub fn term_in_at(&self, scope: &Scope, depth: usize, t: TmId) -> String {
    pub fn term_under(&self, taken: &mut Names, floor: usize, t: TmId) -> String {
    pub fn truncate(&mut self, len: usize) {
    pub fn unreserve_quiet(&mut self, name: &str) {
    pub fn with_level_names(mut self, names: Vec<Arc<str>>) -> Printer<'g> {
    pub fn with_output_cap(mut self, bytes: usize) -> Printer<'g> {
    pub fn with_written_levels(mut self, texts: Vec<Arc<str>>) -> Printer<'g> {
    pub fn writing_labels(mut self, write: NameWriter) -> Printer<'g> {
    pub fn writing_names(mut self, write: NameWriter) -> Printer<'g> {
    pub(crate) fn collect_fixed_names_and_labels(
    pub(crate) fn depth(&self) -> usize {
    pub(crate) fn is_empty(&self) -> bool {
    pub(crate) fn mentions_the_nearest(&mut self, ts: &Terms, t: TmId) -> bool {
    pub(crate) fn nodes_walked(&self) -> u64 {
    pub(crate) fn past(&mut self, ts: &Terms, t: TmId) -> (u32, u64) {
    pub(crate) fn pi_binder_used(&self, t: TmId) -> bool {
    Renamed(usize, Arc<str>),
    Reserved(Arc<str>),
    seen: Walked,
    spare_levels: Option<fn(u32) -> String>,
    stack: antt_terms::StackBudget,
    std::panic::panic_any(antt_terms::store::ResourceLimitExceeded {
    struct Lcg(u64);
    suffixes: std::collections::BTreeMap<u64, u32>,
    t: TmId,
    taken: Names,
    taken: u32,
    terms: &'g Terms,
    Times,
    times_uses: std::cell::RefCell<FieldsUsed>,
    told: u32,
    ts: &Terms,
    type Output = Arc<str>;
    underscore_labels: Vec<usize>,
    undo: Vec<Undo>,
    use super::*;
    walked: std::cell::Cell<u64>,
    while let Some((t, i)) = work.pop() {
    while let Some((t, under)) = work.pop() {
    while let Some((t, under)) = work.pop() {
    while let Tm::RecTy(fs) = ts.get(end)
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
    } else {
    })
    };
    };
#![allow(clippy::disallowed_types)]
#[allow(
#[allow(dead_code)] // (the kernel's unit tests call it)
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cold]
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Default)]
#[derive(Clone, Default)]
#[derive(Default)]
#[derive(Default)]
#[inline(never)]
) -> (Arc<[bool]>, u64) {
) -> Result<String, String> {
)]
// (Not `crate::hashed::Map`, the type without iteration: the kernel's tests compile this file too, and the
// Copyright 2026 Anthropic PBC
// kernel cannot depend on antt-text, where that type lives. The maps and the set here are looked up and filled, and
// SPDX-License-Identifier: Apache-2.0
// walked by this file's tests alone, which assert on each entry by itself.)
//!
//!
//!
//!                                                                 another declaration in view has a c
//!                                                                 {0 : t; 1 : t; …}, flat, tighter than →
//!     | (x : t) × t × …                                           the positional record type
//!     | t t | the t t | Type ℓ | c {ℓ, …}                       application (left-assoc)
//!     | t.f                                                       projection
//!     | x | c | X.c | {f : t; …} | record {f = t; …} | (t)       X.c: a constructor by its sort, where
//! ```
//! ```text
//! `refusal.rs`, beside this file, prints them by this. It knows the core syntax and the binder-name hints
//! A plain printer for core terms. The kernel prints nothing: a refusal of its carries the terms that it shows, and
//! and nothing else, and uses the kernel's public items only. The kernel's unit tests compile this
//! file by its path, which is why it says `antt_terms::` and never `crate::`.
//! Grammar printed (lowest precedence first):
//! Shadowed or hint-less binder names are made unique by suffixing, so the output re-parses to
//! t ::= λx. t | let x : t = t in t | (x : t) → t | t → t        binders, arrows (right-assoc)
//! the same de Bruijn term.
///
///
///
///
/// # Panics
/// # Panics
/// (The printer itself only pushes, pops and asks for fresh names. The undoable half is for
/// [`as_it_is`] for a field's name: a plain number stands bare.
/// [`CUT_MARKER`]. The bound is needed because a term is printed as a tree, whatever it shares: forty shared nodes can
/// [`fields_used`]'s answers, by the record type's node. Look up and fill only: Clippy's ban does not see
/// [`free_indices`] for the passes that ask about many parts of one print: those behind `pi_uses` and `times_uses`, which binders of a spine each part mentions;
/// [`occurs`] for many questions about parts of one term: where an index was sought in vain, it is not sought again.
/// [`Printer::term_in`] for every term printed in that scope (the core text front end's `print`;
/// `docs/kernel/cubical.md`, "Dead positions".) A point constructor as a head gets its parentheses from [`Printer::in_parentheses`].
/// `live_scope.rs` in `antt-elab`, which keeps a context's names in this table and prints
/// `Printer::fixed_names`, whether a field's type mentions something from outside its record type; the copier, which binders a case or a call mentions; antt-elab's `Seen::placed`, what only a kept call mentions. `free_indices` goes through
/// `xk` is k ≥ 3), so that [`Names::fresh`] is the base if free, else one past the highest
/// A level after `Type` is an atom: `Type 0`, `Type α0`, but `Type (α0 + 1)`, `Type (1 ⊔ α0)`.
/// A literal is written whole or not at all: the first digits of a number read as another number. A payload of more than `longest` bytes is not even written out to
/// A native literal as it is written where no text of more than `longest` bytes is shown (`None`: a print of any length): in its extension's syntax, decimal for ℕ. If
/// A record type with at least two fields named exactly `0`, `1`, …, in order: what the text
/// a shared node once for each number of binders above it: a chain of n types, each of which holds the one before it as its domain and as its codomain, is walked as n² pairs or
/// An argument's place in a surface name (`antt_text::atoms::HOLE`, which this file cannot name).
/// Appended where a capped print stopped ([`Printer::with_output_cap`]); `report::cap` leaves a
/// ascending ([`Names::held_from`]; none is kept for the placeholders `_` and `‹hidden›`).
/// At which precedence the head of an application, or of `@`, is printed. `Type ℓ` and an extension
/// be measured. Each byte of a payload makes a byte or more of text in `nat`'s, `char`'s and `string`'s syntax, and the decimal conversion of a megabyte takes half a
/// because asking [`occurs`] at each link would walk the rest of the chain each time.
/// Binding strength of a printed form, for parenthesization (weakest first).
/// cubic.
/// cut there ([`CUT_MARKER`]): so whatever asks whether a text is whole, or holds two texts against each other, is told.
/// Display names for a whole scope, settled once by [`Printer::scope`] and reused by
/// field, if any, and so on down make a chain, each of them a link. All the links' answers go into `known` in one pass,
/// fixed names the term mentions, then one per variable in scope, by de Bruijn level — and what
/// For each field of the positional record type `t` (`(a : A) × B × …`): whether a later field's type mentions it, which is
/// for the test that the incremental index answers exactly as it did.
/// format writes as `A × B × …` (one field, or any other naming, keeps the braces form).
/// graph, in which one node can stand many times, and a pass that goes through a node again for the same
/// How a name is written where no format says: as it is, but for a number, which core text quotes, `"0"`. Bare, it would be read as a numeral.
/// If `i` is `u32::MAX` and the walk comes to a binder of `t` before it finds `i`.
/// If `t` is not a positional record type.
/// is gone through once for each index sought in it.
/// is ill typed. It can still stand in an accepted item, under a face that cannot hold:
/// it takes to choose a binder's printed name without scanning them: for every base name, how
/// Its copies share one list: a copy that was taken early, with a goal's record, knows of a hole that the task came to later, which a text that is printed when the task is over may show.
/// many binders it has passed, or which index it looks for; 0 for a pass that carries none). A term is a
/// many taken names ARE the base and which suffixes of it are in use (`x'` is 1, `x''` is 2,
/// map: logarithmic in their number) and the positions that hold one exact name (a sorted list, in which a
/// more by each link of the spine. This remembers something of each node (`Free`), so that the walk enters few of them. Look up and fill only.
/// multiplicities, ascending (`x'` is 1, `x''` is 2, `xk` is k ≥ 3), and the positions that hold exactly the base,
/// name replaced in place is inserted or removed: few, since binders' names are made to differ); scanning instead made each print quadratic in the depth
/// no number that is shown can be taken for a goal's when it is not one; and where the text has no hole, as in the default, a metavariable is shown by its own number.
/// number learns nothing new. Without this record forty nodes, each holding the one before it twice, are
/// numbered by its rank among the holes, which is also its goal's number. Every other metavariable has the number of holes plus its rank among the others, in the order in which they were made. So
/// of binders above it.
/// of the scope it starts under, and hover information for a file — one print per identifier —
/// pass visited, a shared node once for each number
/// Per base: how many taken names ARE the base, the suffixes of it in use with their
/// print as 2⁴⁰ leaves. antt-elab's displays stop at the same place, and a compile-time check there holds the two equal.
/// recursion: it runs over terms as deep as any the kernel accepts, in constant stack. A shared node
/// same traversal as [`occurs`], collecting instead of searching — with the number of nodes the
/// search ([`Names::held_from`]). Names are pushed and popped as the printer passes binders; a name can also be
/// second, which no step counts. (Of an extension whose text is shorter than its payload, such a literal gets the mark though its text might have fitted.)
/// suffix in use; and which positions hold exactly it, so that how many names hide a name is a
/// Suffixes from this one on are not counted, so that counting on from the highest cannot overflow. A name with such a suffix may be taken, so [`Names::fresh`] goes on from a name at this bound.
/// taken with no position ([`Names::reserve`]) or replaced in place ([`Names::rename`]) — both
/// text ending in it as it is.
/// that is longer than `longest`, `Err`: a mark that says what it is and how large, `‹nat literal of 1048577 bytes›`. The text ENDS with that mark, and is marked as
/// The free de Bruijn indices of `t` (relative to `t`'s context), by one worklist pass — the
/// The names taken while a term is printed — the enclosing definition's level parameters, the
/// The numbers under which the metavariables of a task are shown. There is one space of numbers. The holes of the text take the first numbers: each is
/// The printer's cold exit below its stack budget (see `Printer::probe_stack`).
/// The recursive original of [`occurs`], kept for the test that the worklist agrees with it.
/// The scanning original of [`Names::fresh`] — one pass over every taken name per call — kept
/// the surface elaborator keeps its names live instead: `live_scope.rs` in `antt-elab`).
/// through it.) Everything is O(1) per name, up to hashing it, the suffixes one base carries (a sorted
/// through this alias.
/// type would take what follows them for their own, so as a head they get parentheses. (Such a head
/// undoably, rolled back to a [`Names::mark`] or with the pop of the innermost name of the time.
/// walked as a tree of 2⁴⁰ leaves.
/// What [`FreeIndices`] remembers of a node. To keep every node's indices would cost the square of a long chain over many variables that shares nothing.
/// What [`Printer::collect_fixed_names`]'s walk over a term carries.
/// What a pass over a term has been through: a node, with the number that the pass carries to it (how
/// when a print names it. Also how many nodes were visited to find out. `t`, the positional record type that is its last
/// Where the printing of one term that a kernel refusal shows stops, and marks the cut: 4,096 bytes with a space and
/// Whether `found` says yes of a node of `t`, by the same traversal.
/// Whether a decimal suffix has a prime before it behind `base` ([`Names::suffixed`]).
/// Whether de Bruijn index `i` (relative to `t`'s context) occurs in `t`. A worklist, not a
const COUNTED_BELOW: u64 = 1 << 63;
enum Prec {
enum Undo {
fn head_prec(head: Tm) -> Prec {
fn is_a_place(name: &str) -> bool {
fn level_atom(s: &str) -> String {
fn stack_exhausted(stack: antt_terms::StackBudget) -> ! {
fn wants_a_prime(base: &str) -> bool {
impl FreeIndices {
impl MetaNumbers {
impl Names {
impl Occurs {
impl Scope {
impl std::ops::Index<usize> for Names {
impl<'g> Printer<'g> {
impl<'o> Fixed<'o> {
mod live_names_random {
pub const CUT_MARKER: &str = "…[cut: the text would exceed the display's cap]";
pub const SHOWN_BYTES: usize = 4_096 - 1 - CUT_MARKER.len();
pub fn as_it_is(name: &str) -> std::borrow::Cow<'_, str> {
pub fn free_indices(ts: &Terms, t: TmId) -> (std::collections::BTreeSet<u32>, u64) {
pub fn holds(ts: &Terms, t: TmId, found: &dyn Fn(Tm) -> bool) -> bool {
pub fn occurs(ts: &Terms, t: TmId, i: u32) -> bool {
pub struct FreeIndices {
pub struct MetaNumbers {
pub struct Names {
pub struct Occurs {
pub struct Printer<'g> {
pub struct Scope {
pub(crate) const HOLE: char = '◌';
pub(crate) fn a_label_as_it_is(name: &str) -> std::borrow::Cow<'_, str> {
pub(crate) fn fields_used(
pub(crate) fn fresh_by_scanning(taken: &[Arc<str>], base: Arc<str>) -> Arc<str> {
pub(crate) fn literal(
pub(crate) fn occurs_rec(ts: &Terms, t: TmId, i: u32) -> bool {
pub(crate) fn positional(ts: &Terms, fs: Fields) -> bool {
pub(crate) type FieldsUsed = HashMap<TmId, Arc<[bool]>, antt_terms::store::FixedState>;
struct Base {
struct Fixed<'o> {
struct Free {
type Walked = std::collections::HashSet<(TmId, u32), antt_terms::store::FixedState>;
use antt_terms::published::NameWriter;
use antt_terms::syntax::{Fields, Name, Terms, Tm, TmId};
use std::collections::HashMap;
use std::sync::Arc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
