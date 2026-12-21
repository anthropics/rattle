













































                        && matches!(g.def(s).expect("held").body, DefBody::Symbol(_))
                        .extend(Made::Unfolding.above(name).map(str::to_string));
                        a,
                        b: its,
                        by.entry(s).or_default().push(name_of(g, it));
                        retargeted(self.g.terms(), s, *x, (a, b))
                        ty: ours,
                    &levels,
                    if let ItemRef::Def(s) = *below
                    let fields = ts.add(Tm::RecTy(r.fields));
                    let formed = x.sorts.iter().map(|it| it.formation_ty);
                    let params = (0..r.params.len()).rev().map(|k| ts.field(r.params, k));
                    let x = self.g.data(x).expect("held");
                    let x = termmap::outside_a_task(self.g.limits().stack, |s| {
                    params.fold(fields, |t, (x, ty)| ts.add(Tm::Pi(x, ty, t)))
                    self.g,
                    self.g.set_limits(limits.with_max_steps(FOR_A_SHUT_BODY));
                    self.moved
                    self.moved.extend(own);
                    Statement::Equal {
                    types_part(self.g, levels, x.expect("a type that was checked"), *y)
                    Vec::from_iter(formed.chain(x.cons.iter().map(|it| it.ctor_ty)))
                    {
                    }
                    });
                    },
                (part.or((its.len() != ours.len()).then(String::new))).map(|it| ("data", it))
                );
                .chars()
                .collect();
                .map(|(key, now)| format!("verdict\t{key}\tno row\t{now}")),
                .replace('\n', " ")
                .take(200)
                .to_string()
                _ => None,
                for below in g.mentions_of(it) {
                if !what.starts_with("shut") {
                if by == "shut" {
                ItemRef::Def(d) if is_a_helper(&name) => Some((helper(g, &name, d), name)),
                let (by, limits) = (self.read_by(b), self.g.limits());
                let [a, b] = [a, b].map(|r| self.g.record(r).expect("held"));
                let [its, ours] = [a, b].map(|r| {
                let [its, ours] = [a, b].map(|x| {
                let fields = ts.arg_vec(fields).into_iter();
                let fields = Vec::from_iter(fields.map(|t| retargeted(ts, s, t, ids)));
                let goal = head_of(self.g, ours);
                let kind = if same.is_some() { "body" } else { "undecided" };
                let levels = &self.g.data(b).expect("held").level_names;
                let mut pairs = [(a.formation_ty, b.formation_ty), (its, ours)].into_iter();
                let part = its.iter().zip(&ours).find_map(|(x, y)| {
                let part = pairs.find_map(|(x, y)| types_part(self.g, &b.level_names, x, y));
                let places = (same != Some(true)).then(|| parting(self.g, &levels, a, its));
                let same = holds(
                let sorts = &self.g.data(x).expect("held").sorts;
                let ts = self.g.terms();
                None
                order.push(it);
                part.map(|it| ("record", it))
                return None;
                self.g.set_limits(limits);
                self.has_its_like(name, a);
                self.lines.push(format!("verdict\t{key}\t{was}\t{now}"));
                self.lines.push(format!("{kind}\t{name}\t{below}\t{what}"));
                self.renamed.insert(name.to_string(), copy);
                Some(("seal", types_part(self.g, &levels, whole.0, whole.1)?))
                Some((kind, format!("{by}\t{goal}\t{}", places.flatten()?)))
                sorts.iter().map(|it| it.name.to_string()).collect()
                Tm::Con(ConRef { data, ..it }, ts.args(&fields))
                work.extend(g.mentions_of(it).iter().map(|&below| (below, false)));
                work.push((it, true));
                }
                }
                }
                });
                });
                });
            && !heads.iter().any(|it| is_a_helper(it));
            && !names.iter().any(|it| self.renamed.contains_key(*it))
            && heads[0] != heads[1]
            (_, None) => None,
            (copies.get(&it).or(self.renamed.get(&it)).cloned()).unwrap_or(it)
            (DefBody::Checked(a), DefBody::Checked(its)) => {
            (DefBody::Sealed, DefBody::Sealed) if !self.moved.contains(name) => {
            (DefBody::Symbol(_), DefBody::Symbol(_)) => Some(("seal", String::new())),
            (ItemRef::Data(a), Some(ItemRef::Data(b))) => {
            (ItemRef::Def(a), None) => {
            (ItemRef::Def(a), Some(ItemRef::Def(b))) => self.definitions(name, copy, (a, b)),
            (ItemRef::Record(a), Some(ItemRef::Record(b))) => {
            (named.filter_map(|(name, it)| match it {
            (Tm::SubTy(stated, _, _), DefBody::Sealed) => stated,
            .collect()
            .filter(|_| is_a_helper(name));
            .get(&helper(g, name, a))
            // (a declaration that has lost its body stands by its signature: its row tells)
            // (an `abbrev` with an `unfolding` line has no symbol of its own)
            [a, b].map(|t| head_of(g, t)),
            _ => "shut",
            _ => d.ty,
            _ => None,
            _ => None,
            _ => return None,
            _ => return String::new(),
            _ => Some(("type", "another kind of item".into())),
            _ if !is_a_member(of) => "open",
            antt_text::Session::on_globals(&mut *self.g).taking_bodyless(Bodyless::Any);
            by
            continue;
            continue;
            continue;
            DataName::Record(r) => ItemRef::Record(r),
            DataName::Sort(s) => ItemRef::Data(s.data),
            false => Some("another number of levels".into()),
            for it in g.item_refs() {
            forms = true;
            if now.split(':').next() != was.split(':').next() {
            if of_a_form {
            if ready {
            left.iter()
            let (a_definition, bytes) = (take(&mut first) == [1], take(&mut first));
            let (key, was) = row.split_once('\t').expect("a row");
            let [a, b] = [a, b].map(|t| shown(g, levels, depth, t));
            let it = it.to_string();
            let key = keys.find(|it| !out.contains_key(it)).expect("one is free");
            let mut by: Map<DefId, Vec<String>> = Map::new();
            let mut keys = (0..).map(|k| format!("{prefix}{} {k}", d.name));
            let name = String::from_utf8_lossy(take(&mut first));
            let named = self.own.iter().map(|it| (name_of(g, *it), *it));
            let now = left.remove(key).unwrap_or("no row".into());
            let why = (d.errors.first()).map_or(String::new(), |e| format!(": {}", told(Some(e))));
            let why: String = why
            n >>= 7;
            None => self.count("differ, no line"),
            None => Vec::new(),
            None if here.is_none() && !is_a_helper(name) => self.count("only in the first"),
            out.insert(key, format!("{}{why}", d.status.name()));
            out.push(n as u8 | 0x80);
            return "open";
            return "open";
            return "unfoldable";
            return None;
            return None;
            return None;
            return Some(("type", places));
            return Some(format!("{a}\t{b}"));
            return;
            return;
            self.count("items");
            self.item(&name, a_definition, bytes);
            self.lines.push(format!("not held\t{name}\t{below}\t{why}"));
            self.moved.insert(name.to_string());
            self.renamed.insert(name.to_string(), copy);
            Some((kind, what)) => {
            Some(_) => vec![name.to_string()],
            Some(by) if by.iter().any(another) => "unfolded",
            Some(ItemRef::Data(x)) => {
            Tm::Con(it, fields) if it.data == from => {
            Tm::DataTy(it, at) if it.data == from => Tm::DataTy(SortRef { data, ..it }, at),
            Tm::DataTy(s, _) => return name_of(g, ItemRef::Data(s.data)),
            Tm::Def(d, _) => return name_of(g, ItemRef::Def(d)),
            Tm::Elim(it, at) if it.data == from => Tm::Elim(SortRef { data, ..it }, at),
            Tm::PathCon(it, at) if it.data == from => Tm::PathCon(ConRef { data, ..it }, at),
            Tm::Pi(_, _, t) | Tm::Let(_, _, _, t) | Tm::App(t, _) | Tm::The(_, t) => t,
            Tm::RecordTy(r, _) => return name_of(g, ItemRef::Record(r)),
            Tm::SubTy(_, face, _) => Some(g.terms().get(face)),
            true => types_part(self.g, &levels, its, ours),
            ts.children_under(a),
            ts.children_under(b),
            work.push((body(a).unwrap_or(a), body(b).unwrap_or(b), depth));
            || !antt_text::copy::of_one_kind(ts, a, b)
            || xs.is_empty()
            || xs.len() != ys.len()
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if own(it) && met.insert(it) {
            }))
        !the_kernels && !is_trusted(g, it) && name_of(g, it).starts_with(&of)
        "ANTT_READING_TWIN",
        &after.table,
        &first,
        &mut after.globals,
        &mut self,
        &now,
        ("blanks written", with_a_text),
        ("blanks", blanks.len() as u32),
        (a, b): (DefId, DefId),
        (DefBody::Sealed, Tm::SubTy(ty, ..)) => ty,
        (it.iter().rev()).fold(0, |n, b| n << 7 | usize::from(b & 0x7f))
        (like.map(|it| self.renamed.insert(name.to_string(), it.clone()))).is_some()
        (SAID.lock().unwrap()).push(format!("type\t{}\t\t{places}", def.name));
        (self.counts).extend([("rows", rows.len() as u32), ("admitted", admitted as u32)]);
        (self.lines).extend(
        );
        );
        *rest = after;
        *self.counts.entry(what).or_default() += 1;
        .chain(acted().map(|(it, n)| format!("acted {it}={n}")));
        .collect();
        .collect::<String>())
        .filter(|m| m.origin.taken_from_its_file().is_none())
        .insert("modules stopped", stopped as u32);
        .iter()
        .iter()
        .lock()
        .map(|(k, v)| format!("{k}\t{v}\n"))
        .map(|k| g.terms().name(&format!("v{k}")))
        .unwrap()
        // (a helper with a body is looked through; the constant of an `unfold … in` is not, so it is held to the one of its name)
        // (of a host that makes several checks, the first: there the second run ends)
        _ => def.ty,
        _ => None,
        ast.push(Default::default(), crate::ast::Tm::I);
        copy: String,
        counts: std::mem::take(&mut *COUNTS.lock().unwrap()),
        false => g.lookup_data(name).map(|it| match it {
        FIRST_CHECK.call_once(write);
        for d in decls.iter().filter(|d| !d.reused) {
        for row in String::from_utf8_lossy(take(&mut first)).lines() {
        from_the_cache(&format!("{}.", m.name), &m.decls);
        g,
        helpers: None,
        if calls_part
        if here.is_some_and(|it| encoded(self.g, self.table, it) == bytes)
        if is_a_helper(name) && !of_a_form {
        if let Err(why) = session.load_items(&bytes, "", &pool, in_order) {
        if let Some(places) = types {
        if names_a_form(of) || row.is_none_or(|it| self.table.get(it).unfoldable) {
        if tree(self.g, a) == tree(self.g, b) || self.has_its_like(name, a) {
        if walk.term(a) == walk.term(b) || !met.insert((a, b)) {
        ItemRef::Data(x) => g.data(x).expect("held").admission,
        ItemRef::Def(d) => g.def(d).expect("held").admission,
        ItemRef::Record(r) => g.record(r).expect("held").admission,
        items.for_each(Vec::clear);
        let (home, members) = crate::elab::symbol_members(&its).unwrap_or_default();
        let (it, after) = rest.split_at(digits);
        let (levels, whole, bodies) = (y.level_names.clone(), (x.ty, y.ty), (x.body, y.body));
        let (names, rest) = strings(bytes);
        let (pool, in_order) = (antt_text::Pool::new(0), antt_text::Schedule::Fifo);
        let (Tm::Def(_, at), holder) = (ts.get(t), Made::Unfolding.below(&helper(t)?.name)) else {
        let (xs, ys, heads) = (
        let [its, ours] = [x, y].map(|d| match (self.g.terms().get(d.ty), d.body) {
        let [x, y] = [a, b].map(|d| self.g.def(d).expect("held"));
        let admitted = rows.values().filter(|it| *it == "admitted").count();
        let another = |it: &String| !it.ends_with(FIRST) && !is_a_member(it);
        let below = if below { "below" } else { "" };
        let below = names.iter().any(|it| self.moved.contains(*it));
        let bytes = with_strings(&Vec::from_iter(names.iter().map(|it| &**it)), rest);
        let calls_part = matches!(ts.get(a), Tm::App(..))
        let copies: BTreeMap<_, _> = own.iter().map(|it| (it, format!("{it}{FIRST}"))).collect();
        let copy = new(&name);
        let digits = 1 + rest.iter().take_while(|b| **b >= 0x80).count();
        let face = sealed.and_then(|it| match g.terms().get(g.def(it)?.ty) {
        let first = std::fs::read(first).expect("ANTT_READING_IN");
        let g = &*self.g;
        let g = &*self.g;
        let helpers = self.helpers.get_or_insert_with(|| {
        let here = find(self.g, name, a_definition);
        let is_a_member = |it: &str| members.iter().any(|m| it.strip_prefix(home) == Some(m));
        let its = name_of(g, ItemRef::Def(symbol));
        let levels = Vec::from_iter((0..at.len()).map(|k| ts.level_arg_id(at, k)));
        let like = helpers
        let moved = match (find(self.g, &copy, a_definition).expect("loaded"), here) {
        let mut left = rows.clone();
        let mut session =
        let mut work = vec![(root, false)];
        let n = number(&mut rest);
        let name = name_of(g, ItemRef::Def(d));
        let names: Vec<String> = names.iter().map(new).collect();
        let new = |it: &&'_ str| {
        let of_a_form = names_a_form(Made::Unfolding.above(name).unwrap_or(name));
        let own: Vec<String> = match here {
        let row = sealed.and_then(|it| self.table.row_of_definition(it));
        let sealed = g.lookup(of);
        let Some(of) = Made::Unfolding.above(&name) else {
        let Some(Tm::CofSym(symbol)) = face else {
        let the_kernels = matches!(it, ItemRef::Def(d) if g.is_prelude(d));
        let types = match x.level_params == y.level_params {
        let unfolded = self.unfolded.get_or_insert_with(|| {
        let write = || std::fs::write(to, written(g, table, rows)).expect("ANTT_READING_OUT");
        lines,
        match bodies {
        match moved {
        match unfolded.get(&symbol) {
        moved: Default::default(),
        name: &str,
        number(&mut out, it.len());
        out.extend((bytes.len() as u32).to_le_bytes());
        out.extend(bytes);
        out.extend(it.bytes());
        out.push(n as u8);
        own: own_items(g),
        put(&[matches!(it, ItemRef::Def(_)).into()]);
        put(&encoded(g, table, it));
        put(name_of(g, it).as_bytes());
        renamed: Default::default(),
        report(g, table, rows, &first, "ANTT_READING_REPORT");
        return "something is left open".into();
        return format!("(a large term; its head: {})", head_of(g, t));
        return;
        Some((tree(g, g.lookup(&holder)?), levels))
        Some(ts.add(match ts.get(node) {
        static FIRST_CHECK: std::sync::Once = std::sync::Once::new();
        std::str::from_utf8(rest.split_off(..n).expect("a string")).expect("a string")
        t = match g.terms().get(t) {
        table,
        Tm::Def(d, _) => g.def(d).filter(|it| is_a_helper(&it.name)),
        true => g.lookup(name).map(ItemRef::Def),
        unfolded: None,
        while !first.is_empty() {
        while let Some((it, ready)) = work.pop() {
        while n >= 0x80 {
        work.extend((xs.iter().zip(ys).rev()).map(|(x, y)| (x.0, y.0, depth + x.1)));
        {
        {
        || holds(g, levels, Statement::EqualTypes { a, b }) == Some(true);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if body(a).or(body(b)).is_some() {
        } else if form(a).is_some() && form(a) == form(b) {
        }))
        }),
        });
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
    (!equal).then(|| parting(g, levels, a, b)).flatten()
    (!forms).then(String::new)
    (all.collect(), rest)
    (antt_text::session::item_name(g, it).expect("held")).to_string()
    (modules.iter()).map(|m| (format!("{}.", m.name), &m.decls[..]))
    (owner.to_string(), tree(g, d))
    (SAID.lock().unwrap()).extend(decls.iter().filter(|d| d.reused).map(line));
    (SAID.lock().unwrap()).push(format!("fell\t{name}\t\t{}", told(refusal)));
    )
    ) -> Option<(&'static str, String)> {
    *from = rest;
    .as_bytes());
    // (a run that left its last comparison to the kernel ends clean, and may yet be refused)
    /// for each symbol, the items that mention it
    /// the helpers of the first reading that have another name here
    /// Whether this reading has a helper that is the same tree as `a`, the first reading's `name`. It stands for `name` from now on.
    /// Who can read the body that `d` holds.
    [&out, rest].concat()
    ];
    acts(Flip::Nodes);
    admission.is_trusted()
    after: impl FnOnce() -> Result<Checked, String>,
    antt_text::binary::encode(g, &[it], &signature).expect("an admitted item")
    at_the_end(&mut c.globals, &c.table, &rows);
    at_the_end(&mut g, table, &rows_of(rows_of_modules(all)));
    base: &Checked,
    blanks: &[Filling],
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    COUNTS
    COUNTS.lock().unwrap().extend(counts);
    counts: BTreeMap<&'static str, u32>,
    fn count(&mut self, what: &'static str) {
    fn definitions(
    fn has_its_like(&mut self, name: &str, a: DefId) -> bool {
    fn item(&mut self, name: &str, a_definition: bool, bytes: &[u8]) {
    fn number(out: &mut Vec<u8>, mut n: usize) {
    fn number(rest: &mut &[u8]) -> usize {
    fn read_by(&mut self, d: DefId) -> &'static str {
    fn to(&mut self, rows: &Rows, mut first: &[u8]) {
    for (prefix, decls) in rows.filter(|it| it.0.starts_with(&of)) {
    for _ in 0..idle_nodes(ast.tree()) {
    for it in own_items(g) {
    for it in strings {
    for m in all
    for root in roots.into_values() {
    format!("{:?} {code}{limit}", e.kind)
    from_the_cache(&c.kernel_name(""), &c.decls);
    g
    g: &'a mut Globals,
    held.lines.push(counts);
    held.to(rows, first);
    helpers: Option<BTreeMap<(String, TreeDigest), String>>,
    if let Some(places) = types_part(g, &def.level_names, alone, ty) {
    if let Some(to) = var("ANTT_READING_OUT") {
    if termmap::size_at_most(g.terms(), t, 4000).is_none() {
    if var("ANTT_READING_TWIN").is_none() {
    if var("ANTT_READING_TWIN").is_some() {
    it
    let (from, data) = ids;
    let (it, rest) = rest.split_at(u32::from_le_bytes(*n) as usize);
    let (mut met, mut order) = (Met::new(), Vec::new());
    let (mut out, of) = (Rows::new(), var("ANTT_READING_OF").unwrap_or_default());
    let (mut work, mut met, mut forms) = (vec![(a, b, 0)], Met::new(), false);
    let (n, rest) = from.split_first_chunk().expect("a length");
    let (ts, mut walk) = (g.terms(), Walk::new(g, &unrenamed));
    let admission = match it {
    let all = (0..number(&mut rest)).map(|_| {
    let body = |t| helper(t).and_then(|it| it.body.held());
    let code = e.message.matter().map_or("", crate::matter::Matter::code);
    let counts = (held.counts.iter().map(|(it, n)| format!("{it}={n}")))
    let counts = [
    let counts = format!("count\t{}\n", Vec::from_iter(counts).join(";"));
    let def = g.def(d).expect("admitted");
    let equal = walk.term(a) == walk.term(b)
    let first = written(&base.globals, &base.table, &rows(base));
    let fixed = |it| matches!(it, Unfolding | Symbol(_) | Belows | Generated | Eliminator);
    let form = |t| {
    let helper = |t| match ts.get(t) {
    let levels: Vec<&str> = levels.iter().map(|it| &**it).collect();
    let limit = if e.at_a_limit() { " (a limit)" } else { "" };
    let line = |d: &DeclReport| format!("not held\t{prefix}{}\t\tit came from the cache", d.name);
    let mut after = after().expect("antt info has checked this text");
    let mut held = Held {
    let mut lines = std::mem::take(&mut *SAID.lock().unwrap());
    let mut out = antt_text::binary::MAGIC.to_vec();
    let mut out = Vec::new();
    let mut put = |bytes: &[u8]| {
    let mut rest = &bytes[antt_text::binary::MAGIC.len()..];
    let mut walk = Walk::new(g, &unrenamed);
    let now = rows(&after);
    let of = var("ANTT_READING_OF").unwrap_or_default();
    let own = |it: ItemRef| {
    let owner = name.split(".@").next().expect("a first part");
    let printer = antt_text::print::Printer::of(g, g.limits().stack);
    let roots = g.item_refs().filter(|it| own(*it));
    let roots: BTreeMap<_, _> = roots.map(|it| (name_of(g, it), it)).collect();
    let rows = rows_of(rows_of_modules(&c.modules).chain([(c.kernel_name(""), &c.decls[..])]));
    let rows = |c: &Checked| rows_of([(c.kernel_name(""), &c.decls[..])].into_iter());
    let scope: Vec<_> = (0..depth)
    let signature = |x| table.data_sig(x).cloned();
    let Some(e) = refusal else {
    let stands = |name: &str| (rows.get(&format!("{name} 0"))).is_none_or(|it| !it.contains(':'));
    let stopped = modules.iter().filter(|m| m.stopped.is_some()).count();
    let text = printer.with_level_names(levels.to_vec()).term(&scope, t);
    let ty = match (&def.body, g.terms().get(def.ty)) {
    let with_a_text = blanks.iter().filter(|it| it.outcome.is_ok()).count() as u32;
    let words = Vec::from_iter(text.split_whitespace()).join(" ");
    lines.retain(|it| it.split('\t').nth(1).is_some_and(stands));
    lines: Vec<String>,
    loop {
    match a_definition {
    moved: BTreeSet<String>,
    number(&mut out, strings.len());
    order
    out
    out
    own: Vec<ItemRef>,
    put((rows
    reason = "a test build's report: nothing that is saved goes by it"
    renamed: BTreeMap<String, String>,
    report(
    segments(name).any(|it| matches!(it, Segment::Made(it) if !fixed(it)))
    Some(g.judge(&levels, it).ok()?.is_some())
    std::env::var(name).ok()
    std::fs::write(var(to).expect(to), held.lines.join("\n")).expect(to);
    std::process::exit(0)
    table: &'a Table,
    termmap::map_nodes_of_a_graph(ts, s, t, false, &mut |s, _, node| {
    unfolded: Option<Map<DefId, Vec<String>>>,
    use Made::{Belows, Eliminator, Generated, Symbol, Unfolding};
    var("ANTT_READING_SHUTS_THE_CACHE").is_some()
    Walk::new(g, &unrenamed).definition(g.def(d).expect("held"))
    while let Some((a, b, depth)) = work.pop() {
    words.chars().take(260).collect()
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
    } else if let Some(first) = var("ANTT_READING_IN") {
    })
    });
    };
    };
    };
    };
    };
    };
    };
    };
#![allow(
) {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `tools/second-reading/README.md` has the variables and the lines of the report.
//! asks whether the two convert, writes its report and ends the process.
//! The first run writes the items that it admitted. The second, under flips, has the kernel check those that differ beside its own,
//! Two readings of one text, held together by the kernel: for a build that tests antt (`tools/cfg/second-reading.toml`).
/// [`parting`], if the kernel does not find the two types equal.
/// `after` checks the text of `base` with its blanks written out.
/// `name` ends clean only without the flips.
/// `None`: the kernel could not tell.
/// `t`, naming the data declaration `to` where it named `from`.
/// A helper by the declaration that it is made for, and by what it is.
/// For a twin `antt info` compares no items, so it keeps an edit that moves an item and no status.
/// The first place where two trees part, with helpers looked through. `None`: they part only in which of two equal `unfold … in`s they name.
/// The head of a term, or of what a type ends in.
/// The lines that are said while the run is under way.
/// The rows, then each item's name, whether it is a definition, and its bytes: each behind its length.
/// The second reading's session, while the first reading's items are held to it.
/// The status of each declaration that this run read, by its name and its number among those of that name; with the refusal, if it has one.
/// The steps for the question whether two bodies convert that nobody can unfold.
/// The strings of an item's bytes, which stand first (`antt_text::binary`), and what follows them.
/// The type of `d`, less its seal, against `alone`, its signature as read with no body in sight.
/// What the name of an item of the first reading ends in, where the second has an item of that name.
/// What this run elaborated, each item after those that it mentions.
/// Whether antt made the definition for a part of another, under a name that can turn on the order of reading.
const FIRST: &str = ".@first";
const FOR_A_SHUT_BODY: u64 = 3_000_000;
fn at_the_end(g: &mut Globals, table: &Table, rows: &Rows) {
fn encoded(g: &Globals, table: &Table, it: ItemRef) -> Vec<u8> {
fn find(g: &Globals, name: &str, a_definition: bool) -> Option<ItemRef> {
fn from_the_cache(prefix: &str, decls: &[DeclReport]) {
fn head_of(g: &Globals, mut t: TmId) -> String {
fn helper(g: &Globals, name: &str, d: DefId) -> (String, TreeDigest) {
fn holds(g: &Globals, levels: &Levels, it: Statement) -> Option<bool> {
fn is_a_helper(name: &str) -> bool {
fn is_trusted(g: &Globals, it: ItemRef) -> bool {
fn name_of(g: &Globals, it: ItemRef) -> String {
fn own_items(g: &Globals) -> Vec<ItemRef> {
fn parting(g: &Globals, levels: &Levels, a: TmId, b: TmId) -> Option<String> {
fn report(g: &mut Globals, table: &Table, rows: &Rows, first: &[u8], to: &str) -> ! {
fn retargeted(ts: &Terms, s: &mut termmap::Uncounted, t: TmId, ids: (DataId, DataId)) -> TmId {
fn rows_of<'d>(rows: impl Iterator<Item = (String, &'d [DeclReport])>) -> Rows {
fn rows_of_modules(modules: &[ModuleReport]) -> impl Iterator<Item = (String, &[DeclReport])> {
fn shown(g: &Globals, levels: &Levels, depth: u32, t: TmId) -> String {
fn strings(bytes: &[u8]) -> (Vec<&str>, &[u8]) {
fn take<'a>(from: &mut &'a [u8]) -> &'a [u8] {
fn told(refusal: Option<&ElabError>) -> String {
fn tree(g: &Globals, d: DefId) -> TreeDigest {
fn types_part(g: &Globals, levels: &Levels, a: TmId, b: TmId) -> Option<String> {
fn var(name: &str) -> Option<String> {
fn with_strings(strings: &[&str], rest: &[u8]) -> Vec<u8> {
fn written(g: &Globals, table: &Table, rows: &Rows) -> Vec<u8> {
impl Held<'_> {
pub use antt_matches::flip::*;
pub(crate) fn a_file_is_checked(c: &mut Checked) {
pub(crate) fn alone(g: &Globals, d: DefId, alone: TmId) {
pub(crate) fn begin_with_idle_nodes(ast: &mut crate::ast::Ast) {
pub(crate) fn fell(name: &str, refusal: Option<&ElabError>) {
pub(crate) fn modules_are_checked(mut g: Globals, table: &Table, all: &[ModuleReport]) -> Globals {
pub(crate) fn statuses_alone<'a, T: 'a>(items: impl Iterator<Item = &'a mut Vec<T>>) {
pub(crate) fn the_cache_is_shut() -> bool {
pub(crate) fn twin(
static COUNTS: Mutex<BTreeMap<&str, u32>> = Mutex::new(BTreeMap::new());
static SAID: Mutex<Vec<String>> = Mutex::new(Vec::new());
struct Held<'a> {
type Levels = [Arc<str>];
type Rows = BTreeMap<String, String>;
use antt_terms::globals::{DataName, DefBody, ItemRef, Statement};
use antt_terms::Globals;
use antt_terms::syntax::{ConRef, DataId, DefId, SortRef, Terms, Tm, TmId};
use antt_text::binary::Bodyless;
use antt_text::names::{Made, Segment, names_a_form, segments};
use crate::elab::{Table, error::ElabError, termmap};
use crate::fillings::Filling;
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::{Map, Set as Met};
use crate::session::{Checked, DeclReport, ModuleReport};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
