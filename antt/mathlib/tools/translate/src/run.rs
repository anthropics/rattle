






                        entries.add(x, crate::closed::Entry { levels: u.slots[k].levels.join(", "), after }, &u.o, b);
                        let Body::Term(b) = u.slots[k].body else { unreachable!() };
                    *room += size;
                    for x in xs { let e = g.entry(x).or_insert((0, (size, k))); *e = (e.0 + 1, e.1.min((size, k))) }
                    if call.1 as usize != s.binders.len() || !plain { continue }
                    if count[id as usize] != 1 || shown(all[k]) || !unwritten(level::item_mask(all[k]).0) { continue }
                    if named[k].iter().flatten().all(|&s| kept[s as usize] && place[&owner[s as usize].0] <= place[&after]) {
                    if size > LARGE || u.0.o.steps > DEAR || *room + size + own > if owner[to as usize].1 && own <= LARGE { LARGE } else { 4 * LARGE } { continue }
                    let (room, own) = (grown.entry(to).or_default(), units[user].0.size(call.3));
                    let (to, plain) = (first[user] + call.3 as u32, s.levels.is_empty() || call.2.split(", ").all(|l| l.starts_with('ℓ') && !l.contains(' ')));
                    let (user, call) = from[&id];
                    let (xs, size) = { let g = texts[&all[k]].unit.lock().unwrap(); let u = &g.as_ref().unwrap().0; (crate::closed::found(u, stop), u.o.nodes.len()) };
                    let id = first[k] + j as u32;
                    let inner = more.get(&k).cloned().unwrap_or_default();
                    let mut g = sum.lock().unwrap();
                    let Some(after) = u.settle(k).and_then(|gs| gs.iter().filter_map(|g| ids.get(g)).map(|&s| owner[s as usize].0).max_by_key(|i| place[i])) else { continue };
                    let Some(size) = u.0.movable(j).map(|x| x + grown.get(&id).unwrap_or(&0)) else { continue };
                    moved.insert(&s.name, (k, j)); more.entry(user).or_default().extend([&[k], &inner[..]].concat()); kept[id as usize] = false;
                    }
                crate::split::translate(t, from[k]);
                for (j, s) in u.0.slots.iter().enumerate() {
                for (k, &x) in xs.iter().enumerate() {
                helper.push(s.kind == "aux");
                ids.insert(s.name.clone(), n);
                if let Body::Data { ctors, .. } = &s.body { for c in ctors { ids.insert(c.0.clone(), n); } }
                if o.2 != 0 { for t in [s.wrapping_sub(1), s + 1] { if owner.get(t as usize).is_some_and(|p| p.0 == o.0 && p.2 == o.2) { todo.push(t) } } }
                if ready { texts.get_mut(&more[k].2).unwrap().lines.push(more[k].3.clone()); continue }
                if std::mem::replace(&mut done[k], true) { continue }
                if std::mem::replace(&mut seen[s as usize], true) { continue }
                let (_, u, xs, _) = m.get_mut().unwrap();
                let (true, Body::Term(b)) = (matches!(s.kind, "thm" | "aux" | "opaque") && s.unfolding.is_empty(), &s.body) else { continue };
                let (xs, slots): (Vec<u64>, Vec<Slot>) = t.closed_slots(&by[k], &dropped).into_iter().unzip();
                let _ = made[i].set((units[k].0.with_bodies(&|x| moved.get(x).map(|&(k, j)| (&units[k].0, j))), used));
                let _ = res[k].set(Mutex::new((from[k], u, xs, t.l.used.iter().copied().collect::<Vec<_>>())));
                let k = again[i];
                let mut u = Unit { o: std::mem::take(&mut t.l.o), slots, unfolds: vec![] };
                let named = u.names(&|x| ids.get(x).copied());
                let o = owner[s as usize];
                let sum: Mutex<Map<u64, (u32, (usize, usize))>> = Default::default();
                let used: Vec<_> = units[k].1.iter().chain(more[&k].iter().flat_map(|&j| &units[j].1)).copied().collect();
                match texts[&i].deps.get(k) { Some(&d) => { stack.push((i, k + 1)); if seen.insert(d) { stack.push((d, 0)) } } None => all.push(i) }
                n += 1
                None => by_module.entry(module_of(i)).or_default().push(i),
                owner.push((*i, s.kind == "thm", s.mutual));
                parallel(threads, all.len(), || (), |_, k| {
                renew(t);
                s.abbrev = u.o.steps <= DEAR && u.o.dag_size(&[*b]) <= LARGE;
                Some(&d) => { stack.push((i, k + 1)); if module_of(d) == module_of(i) && seen.insert(d) { stack.push((d, 0)) } }
                stack.extend(more[k].3.match_indices("closed-").filter_map(|(i, _)| at.get(more[k].3.get(i..i + 19)?)).map(|&j| (j, false)));
                stack.push((k, true));
                sum.into_inner().unwrap()
                todo.extend(names[s as usize].iter().flatten());
                u.rebuild(&dropped);
                }
                }
                });
            (u.open, u.cx.k.low) = (t.open, true);
            *kinds.entry(x.kind).or_default() += 1;
            // for each term: in how many slots, and the smallest item that has it
            each(threads, &from, true, Some(open), |t, k| {
            eprintln!("{} closed terms repeat, {} get names ({:.1} s)", set.len(), entries.by_hash.len(), t0.elapsed().as_secs_f64());
            first.push(n);
            for (&x, e) in &set { by.entry(e.1.1).or_default().insert(x); }
            for (k, c) in calls.iter().enumerate() { for x in c.get().unwrap() { count[x.0 as usize] += 1; from.insert(x.0, (k, x)); } }
            for (k, l) in emit(i, &mut u, &used, &mut None).into_iter().enumerate() { if let Some(e) = entries.by_hash.get(&xs[k]) { more.push((size[k], xs[k], e.after, l)) } }
            for (k, u) in units.into_iter().enumerate() { *texts[&all[k]].unit.lock().unwrap() = Some(made.remove(&k).unwrap_or(u)) }
            for (k, u) in units.iter().enumerate() {
            for _ in 0..2 { let hits = tally(&|x| set.contains_key(&x)); set.retain(|x, _| hits.get(x).is_some_and(|e| e.0 * 2 >= least)) }
            for m in &mut made {
            for s in &mut u.slots {
            for s in &texts[i].unit.lock().unwrap().as_ref().unwrap().0.slots {
            g.0.push((todo[k], (d.sig_needs, d.data_needs)));
            g.1.extend(t.l.used.iter().map(|u| u.0));
            if !entries.by_hash.is_empty() && !shown(all[k]) { u.name_closed(&entries, all[k]) }
            if !seen.insert(r) { continue }
            if base::open_module(&here) { m.insert(name.into(), here.clone()); }
            if e.fail.is_none() && u.l.o.nodes.len() < t.l.o.nodes.len() * 2 + 2000 { d = e; std::mem::swap(&mut t.l, &mut u.l) }
            if let Ok(e) = e { lines.push(print::json(&e, &module)) }
            if w[..k].iter().any(|x| !["instance", "pattern", "unfoldable", "abbrev", "axiom"].contains(x)) { continue }
            k += n;
            let (by, res): (Vec<Set<u64>>, Vec<OnceLock<_>>) = (by.into_values().collect(), from.iter().map(|_| OnceLock::new()).collect());
            let (i, mut u, xs, used) = m.into_inner().unwrap();
            let (mut count, mut from) = (vec![0u32; n as usize], Map::default());
            let (mut moved, mut more, mut grown): (Map<&str, (usize, usize)>, Map<usize, Vec<usize>>, Map<u32, usize>) = Default::default();
            let (mut todo, mut seen) = (roots, vec![false; n as usize]);
            let (mut u, used) = texts[&all[k]].unit.lock().unwrap().take().unwrap();
            let _ = res[k].set((lines, fail));
            let again: Vec<usize> = more.keys().copied().collect();
            let calls: Vec<OnceLock<Vec<(u32, u32, String, usize)>>> = all.iter().map(|_| OnceLock::new()).collect();
            let d = t.translate(todo[k], false);
            let e = crate::split::translate(u, i);
            let e = one(&u.slots[k..k + n]).or_else(|f| { *fail = Some(f); u.slots[k].body = Body::Hole; u.slots[k].abbrev = false; one(&u.slots[k..k + n]) });
            let fail_name = base::item_name(i, "main");
            let from: Vec<ItemId> = by.keys().map(|&k| all[k]).collect();
            let g = u.slots[k].mutual;
            let lines = emit(all[k], &mut u, &used, &mut fail);
            let made: Vec<OnceLock<_>> = again.iter().map(|_| OnceLock::new()).collect();
            let mut by: std::collections::BTreeMap<usize, Set<u64>> = Default::default();
            let mut fail = None;
            let mut g = res.lock().unwrap();
            let mut made: Map<usize, _> = again.into_iter().zip(made.into_iter().map(|x| x.into_inner().unwrap())).collect();
            let mut s = first[k];
            let mut set = tally(&|_| false);
            let mut stack = vec![(k, false)];
            let mut stack = vec![(r, 0)];
            let n = if g == 0 { 1 } else { u.slots[k..].iter().take_while(|s| s.mutual == g).count() };
            let name = match w.get(k + 1) { Some(&"from" | &"use" | &"mod") | None => continue, Some(&"data" | &"record" | &"ruleset") => w[k + 2], Some(x) => x };
            let one = |ss: &[Slot]| attempt(|| if g == 0 { print::emit(&u.o, &ss[0], &opts) } else { print::emit_mutual(&u.o, &ss.iter().collect::<Vec<_>>(), &opts) });
            let place: Map<ItemId, (u32, usize)> = by_module.iter().flat_map(|(&m, is)| is.iter().enumerate().map(move |(k, &i)| (i, (m, k)))).collect();
            let proves = |x: &str| ids.get(x).map_or(steps.contains(x), |&s| owner[s as usize].1);
            let size: Vec<u32> = u.slots.iter().map(|s| if let Body::Term(b) = s.body { sizes[b as usize].1 } else { 0 }).collect();
            let sizes = crate::closed::shapes(&u.o, &[]);
            let Some(k) = w.iter().take(4).position(|&x| x == "pub") else { continue };
            let steps: Set<&str> = fixed.iter().filter(|x| ["Cases", "Short", "Lemmas", "Explicit"].iter().any(|m| x.1.ends_with(m)) && !x.0.ends_with('ᵖ') && !x.0.contains("coded")).map(|x| &**x.0).collect();
            let tally = |stop: &(dyn Fn(u64) -> bool + Sync)| {
            let u = t.other.get_or_insert_with(|| Box::new(Tr::new()));
            let units: Vec<(Unit, Vec<(ItemId, &'static str)>)> = all.iter().map(|i| texts[i].unit.lock().unwrap().take().unwrap()).collect();
            let unwritten = |c: Name| show(c).rsplit('.').next().unwrap().starts_with("_proof_") && decl(c).range.is_none();
            let w: Vec<&str> = l.split_whitespace().collect();
            made = res.into_iter().map(|x| x.into_inner().unwrap()).collect();
            match texts[&i].deps.get(k) {
            parallel(threads, again.len(), || (), |_, i| {
            parallel(threads, all.len(), || (), |_, k| { let _ = calls[k].set(units[k].0.calls(&|j| wanted[first[k] as usize + j], &|x| ids.get(x).copied(), &proves)); });
            println!("tr: {} auxiliary proofs replace their one call", moved.len());
            renew(t);
            renew(u);
            running.lock().unwrap().insert(todo[k], (std::time::Instant::now(), "needs"));
            running.lock().unwrap().remove(&todo[k]);
            seen
            set.retain(|_, e| e.0 >= least);
            texts[&all[k]].unit.lock().unwrap().as_mut().unwrap().0.slots.retain(|_| { s += 1; kept[s as usize - 1] });
            u.name_closed(&entries, ItemId::MAX);
            while let Some((i, k)) = stack.pop() {
            while let Some((k, ready)) = stack.pop() {
            while let Some(s) = todo.pop() {
            writeln!(f, "{}\t{}\t{}\t{fail_name}", level::show_item(i), x.kind, x.msg.replace(['\n', '\t'], " ").chars().take(400).collect::<String>()).unwrap()
            }
            }
            }
            }
            }
            }
            }
            }
            });
            });
            };
        &*Box::leak(Box::new(open))
        // A name that became open after its user was translated leaves the unfolding line.
        // A name that has become open does no harm on an unfolding line, so only its own text is made again.
        // A proof that Lean took out of a definition goes back, if it has one call, whose arguments are distinct variables.
        // A theorem that is shut is three items for antt's kernel, each with the statement; one that is open is one.
        // But what comes after an open theorem waits for its proof, so proofs that take long stay shut.
        _ => decl(c).proj.is_some_and(|p| matches!(decl(p.ctor).kind, Kind::Ctor { ind, .. } if drafted(ind) || base::is_base(ind))),
        by_size(&mut todo);
        clock(false);
        clock(true);
        deps.sort(); deps.dedup();
        each(threads, &todo, true, Some(open), |t, k| { let _ = res[k].set(one_item(t, todo[k])); });
        each(threads, todo, false, None, |t, k| {
        eprintln!("terms translated ({:.1} s)", t0.elapsed().as_secs_f64());
        eprintln!("{n} declarations, {} needed ({:.1} s)", wanted.iter().filter(|&&x| x).count(), t0.elapsed().as_secs_f64());
        eprintln!("{} declarations lose {} unused codes ({:.1} s)", dropped.len(), dropped.values().flatten().filter(|&&x| x).count(), t0.elapsed().as_secs_f64());
        eprintln!("{} items, {} unfold everywhere ({marked} because Lean doesn't mark them irreducible) ({:.1} s)", order.len(), open.len(), t0.elapsed().as_secs_f64());
        for &(u, part) in used { if base::row(u, part).is_some() { continue } here.insert(base::item_name(u, part), crate::names::module_of(u)); }
        for &r in &order {
        for (&i, s) in running.lock().unwrap().iter() { if s.0.elapsed().as_secs() > 15 { eprintln!("  running {} s: {} ({})", s.0.elapsed().as_secs(), level::show_item(i), s.1) } }
        for (k, r) in res.into_iter().enumerate() { let (r, t) = (r.into_inner().unwrap(), texts.get_mut(&all[k]).unwrap()); t.lines = r.0; if r.1.is_some() { t.fail = r.1 } }
        for (k, r) in res.into_iter().enumerate() { let r = r.into_inner().unwrap(); used.extend(&r.deps); needs.entry(todo[k]).or_default().0.extend(&r.extra); texts.insert(todo[k], r); }
        for i in &all {
        for i in &all { let mut g = texts[i].unit.lock().unwrap(); let u = &mut g.as_mut().unwrap().0; for l in u.slots.iter_mut().map(|s| &mut s.unfolding).chain(&mut u.unfolds) { l.retain(|x| !free.contains(x)) } }
        for i in &all { texts[i].unit.lock().unwrap().as_ref().unwrap().0.analyze(&mut dropped, shown(*i) || sigs::on()) }
        for i in is { for l in &texts[i].lines { writeln!(f, "{l}").unwrap() } }
        for k in 0..more.len() {
        for l in std::fs::read_to_string(&p).unwrap().lines() {
        for m in made {
        if !crate::sig::shown(level::item_mask(i).0) {
        if !seen.insert(r) { continue }
        if !sigs::on() {
        if bytes > 1_500_000 { eprintln!("  large: {} {bytes} bytes, {} Lean nodes, {} AnTT nodes, {} variables", level::show_item(i), size(i), u.o.nodes.len(), u.o.vars.len()) }
        if d.fail.is_none() && t.l.dear && matches!(decl(level::item_mask(i).0).kind, Kind::Thm(_)) && !env().twinned.contains_key(&level::item_mask(i).0) {
        if is.iter().all(|i| texts[i].lines.is_empty()) { return }
        if let Some(x) = &texts[&i].fail {
        if new.is_empty() { return new }
        if p.is_dir() { scan_base(&p, &format!("{module}.{n}"), m); continue }
        items::closure_of(&new, threads, &base::is_base).order.into_iter().filter(|&i| known.insert(i)).collect()
        Kind::Ind(i) => drafted(i.all[0]),
        let (mut all, mut seen): (Vec<ItemId>, Set<ItemId>) = Default::default();
        let (mut entries, mut made, least): (crate::closed::Entries, Vec<_>, u32) = (Default::default(), vec![], crate::closed::PLACES);
        let (mut ids, mut first, mut n): (Map<String, u32>, Vec<u32>, u32) = Default::default();
        let (mut owner, mut helper): (Vec<(ItemId, bool, u32)>, Vec<bool>) = Default::default();
        let (p, n) = (e.path(), e.file_name().to_string_lossy().to_string());
        let (r, used) = res.into_inner().unwrap();
        let _ = homes.set(entries.by_hash.iter().map(|(&x, e)| (crate::closed::name(x), crate::names::module_of(e.after))).collect());
        let _ = print::PLAIN.set(ids.iter().filter(|x| owner[*x.1 as usize].1 && !shown(owner[*x.1 as usize].0)).map(|x| x.0.clone()).collect());
        let again = close(&needs, &order);
        let at: Map<String, usize> = more.iter().enumerate().map(|(k, m)| (crate::closed::name(m.1), k)).collect();
        let bytes: usize = lines.iter().map(|l: &String| l.len()).sum();
        let free: Set<String> = all.iter().flat_map(|i| texts[i].unit.lock().unwrap().as_ref().unwrap().0.slots.iter().filter(|s| s.abbrev && s.unfolding.is_empty()).map(|s| s.name.clone()).collect::<Vec<_>>()).collect();
        let here = format!("{module}.{n}");
        let is = &by_module[&mods[k]];
        let marked = stack.len();
        let module = |n: &str| here.get(n).or(fixed.get(n)).or(homes.get().and_then(|h| h.get(n))).cloned().or_else(|| crate::names::names().home(n)).unwrap_or(own.clone());
        let mut d = crate::split::translate(t, i);
        let mut deps: Vec<ItemId> = t.l.used.iter().map(|u| u.0).filter(|&u| u != i).collect();
        let mut done = vec![false; more.len()];
        let mut dropped = Dropped::default();
        let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}/draft/{name}.jsonl")).unwrap());
        let mut fresh = todo.clone();
        let mut here: Map<String, String> = Map::default();
        let mut k = 0;
        let mut kept = wanted.clone();
        let mut lines = vec![];
        let mut more = vec![];
        let mut open: Set<ItemId> = Set::default();
        let mut stack = vec![(r, 0)];
        let mut stack: Vec<ItemId> = order.iter().copied().filter(|&i| { let c = level::item_mask(i).0; open_by_mark(c) || matches!(decl(c).kind, Kind::Def(..)) && decl(c).red != Red::Irreducible }).collect();
        let mut u = Unit { o: std::mem::take(&mut t.l.o), slots: std::mem::take(&mut d.slots), unfolds: t.l.split.unfolds.clone() };
        let mut used: Set<ItemId> = Set::default();
        let name = crate::names::names().module_at(mods[k]);
        let names: Vec<[Vec<u32>; 2]> = names.into_iter().flat_map(|x| x.into_inner().unwrap()).collect();
        let names: Vec<OnceLock<Vec<[Vec<u32>; 2]>>> = all.iter().map(|_| OnceLock::new()).collect();
        let narrow = args.len() > 2;
        let new: Vec<ItemId> = used.into_iter().filter(|i| !known.contains(i)).collect();
        let opts = print::Opts::new(&unfold_names);
        let own = crate::names::module_of(i);
        let reach = |roots: Vec<u32>| {
        let res = Mutex::new((vec![], Set::default()));
        let res: Vec<OnceLock<(Vec<String>, Option<Fail>)>> = all.iter().map(|_| OnceLock::new()).collect();
        let res: Vec<OnceLock<Text>> = todo.iter().map(|_| OnceLock::new()).collect();
        let shown = |i: ItemId| crate::sig::shown(level::item_mask(i).0);
        let Some(n) = n.strip_suffix(".antt") else { continue };
        let start = std::time::Instant::now();
        let unfold_names = |k: u32| u.unfolds[k as usize].clone();
        let used = first_pass(&todo, &mut needs);
        let used: Vec<_> = t.l.used.iter().copied().collect();
        let wanted = reach((0..n).filter(|&s| if narrow { shown(owner[s as usize].0) } else { !helper[s as usize] }).collect());
        lines
        more.sort();
        needs.extend(r);
        open = again;
        order.extend(&todo);
        order.extend(&todo);
        parallel(threads, all.len(), || (), |_, k| {
        parallel(threads, all.len(), || (), |_, k| {
        parallel(threads, all.len(), || (), |_, k| { let mut g = texts[&all[k]].unit.lock().unwrap(); let u = &mut g.as_mut().unwrap().0; u.rebuild(&dropped); let _ = names[k].set(u.names(&|x| ids.get(x).copied())); });
        renew(t);
        running.lock().unwrap().insert(i, (start, "term"));
        running.lock().unwrap().remove(&i);
        slow.iter().take(5).map(|s| format!("{} {:.1} s", level::show_item(s.1), s.0 as f64 / 1e6)).collect::<Vec<_>>().join(", "));
        stack.extend(needs.values().flat_map(|n| &n.0));
        std::thread::sleep(std::time::Duration::from_secs(20));
        t.l.o.steps = t.cx.k.steps;
        Text { unit: Mutex::new(Some((u, used))), lines: vec![], deps, extra: d.extra_needs, fail: d.fail, micros: start.elapsed().as_micros() as u64 }
        todo = more(used, &mut known);
        todo = more(used.into_iter().collect(), &mut known);
        todo.extend(order.iter().filter(|i| texts.contains_key(i) && again.contains(i) && !open.contains(i)));
        u.rebuild(&Map::default());
        used.into_iter().collect()
        while !fresh.is_empty() { let used = first_pass(&fresh, &mut needs); fresh = more(used, &mut known); todo.extend(&fresh) }
        while k < u.slots.len() {
        while let Some((i, k)) = stack.pop() {
        while let Some(i) = stack.pop() { if open.insert(i) { if let Some(n) = needs.get(&i) { stack.extend(&n.1) } } }
        writeln!(f, "{{\"module\":\"{name}\"}}").unwrap();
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
        });
        });
        });
        };
    // A field needs no draft, nor does what the base has, and the first type of a block declares the others.
    // Pass 1: what signatures and bodies need. Items that the translation names beyond the closure join it.
    // Pass 2: the terms.
    // Pass 3: unused codes and declarations are dropped, closed terms get names, and the text is written.
    // The files: in each module every item after what it names.
    // the items that 'used' brings beyond those known
    // the least set with what Lean doesn't mark irreducible, what signatures need, and what the bodies of its members need
    base::load(&format!("{base_dir}/NAMES.tsv"));
    chunked(threads, todo.len(), |k| 500 + if deep { size(todo[k]) } else { 0 }, 400_000, || { let mut t = Tr::new(); t.open = open; t }, f)
    crate::kernel::set_open(open.iter().map(|&i| level::item_mask(i).0));
    crate::names::init(base_dir);
    eprintln!("text made ({:.1} s)", t0.elapsed().as_secs_f64());
    eprintln!("{} items to translate ({:.1} s)", order.len(), t0.elapsed().as_secs_f64());
    fixed.insert("◌≡◌".into(), "std.Path".into());
    for &i in &order {
    for &r in &order {
    for c in items::all_constants() { for r in base::all(c) { if r.part != "fields" { fixed.insert(r.antt.clone(), r.module.clone()); } } }
    for e in std::fs::read_dir(dir).unwrap().flatten() {
    for n in ["Path", "Unit", "tt", "⊥", "∥◌∥₁", "∣◌∣₁"] { fixed.insert(n.into(), "Prim".into()); }
    for n in ["◌↔◌", "◌∨₁◌"] { fixed.insert(n.into(), "std.Logic".into()); }
    let (out, base_dir) = (&args[0], &args[1]);
    let _ = crate::sig::ASKED.set(asked);
    let _ = std::fs::remove_dir_all(format!("{out}/draft"));
    let asked = args[2..].iter().map(|s| find(s).unwrap_or_else(|| { eprintln!("{s} isn't in the dump"); std::process::exit(2) })).collect();
    let bytes: usize = texts.values().flat_map(|t| &t.lines).map(|l| l.len()).sum();
    let cl = items::closure_of(&roots, threads, &base::is_base);
    let close = |needs: &Map<ItemId, (Vec<ItemId>, Vec<ItemId>)>, order: &[ItemId]| {
    let done = written.iter().filter(|&&c| drafted(c) || base::is_base(c) || match &decl(c).kind {
    let drafted = |c: Name| texts.get(&c).is_some_and(|t| t.fail.is_none() && !t.lines.is_empty());
    let emit = |i: ItemId, u: &mut Unit, used: &[(ItemId, &'static str)], fail: &mut Option<Fail>| -> Vec<String> {
    let first_pass = |todo: &[ItemId], needs: &mut Map<ItemId, (Vec<ItemId>, Vec<ItemId>)>| -> Vec<ItemId> {
    let homes: OnceLock<Map<String, String>> = OnceLock::new();
    let mods: Vec<u32> = by_module.keys().copied().collect();
    let more = |used: Vec<ItemId>, known: &mut Set<ItemId>| -> Vec<ItemId> {
    let mut by_module: Map<u32, Vec<ItemId>> = Map::default();
    let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}/fail.tsv")).unwrap());
    let mut fixed: Map<String, String> = Map::default();
    let mut kinds: Map<&str, u32> = Map::default();
    let mut known: Set<ItemId> = order.iter().copied().collect();
    let mut needs: Map<ItemId, (Vec<ItemId>, Vec<ItemId>)> = Map::default();
    let mut open: &'static Set<ItemId> = close(&needs, &order);
    let mut order = cl.order;
    let mut seen: Set<ItemId> = Set::default();
    let mut slow: Vec<(u64, ItemId)> = texts.iter().map(|(&i, t)| (t.micros, i)).collect();
    let mut texts: Map<ItemId, Text> = Map::default();
    let mut todo = order.clone();
    let one_item = |t: &mut Tr, i: ItemId| -> Text {
    let renew = |t: &mut Tr| if t.cx.nodes.len() > 20_000_000 { let o = t.open; *t = Tr::new(); t.open = o };
    let roots: Vec<ItemId> = if sigs::on() { sigs::roots() } else { items::all_constants().into_iter().filter(|c| !env().twinned.contains_key(c)).collect() };
    let running: &'static Mutex<Map<ItemId, (std::time::Instant, &str)>> = Box::leak(Default::default());
    let t0 = std::time::Instant::now();
    let threads = items::threads();
    let written: Vec<Name> = items::all_constants().into_iter().filter(|&c| decl(c).range.is_some()).collect();
    level::load_base(&format!("{base_dir}/NAMES.tsv"));
    parallel(threads, mods.len(), || (), |_, k| {
    println!("tr: {} items, {} MB, drafts for {done} of {} declarations with a source range, failures by kind {:?} (see fail.tsv), {:.1} s; slowest {}", order.len(), bytes >> 20, written.len(), kinds, t0.elapsed().as_secs_f64(),
    scan_base(std::path::Path::new(&format!("{base_dir}/src")), "ml", &mut fixed);
    slow.sort_by(|a, b| b.cmp(a));
    std::fs::create_dir_all(format!("{out}/draft")).unwrap();
    std::fs::write(format!("{out}/changed.tsv"), crate::decast::changed()).unwrap();
    std::thread::spawn(move || loop {
    struct Text { unit: Mutex<Option<(Unit, Vec<(ItemId, &'static str)>)>>, lines: Vec<String>, deps: Vec<ItemId>, extra: Vec<ItemId>, fail: Option<Fail>, micros: u64 }
    todo = order.clone();
    todo.sort_by_cached_key(|&i| std::cmp::Reverse(Some(size(i)).filter(|&s| s > 20_000)));
    while !todo.is_empty() {
    while !todo.is_empty() {
    {
    }
    }
    }
    }
    }
    }
    }).count();
    });
    });
    };
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The passes over all items. The first finds what signatures and bodies must unfold, and so which definitions are open everywhere.
//! The second translates. The third drops what isn't used, names closed terms and writes the text. OUT gets one draft for each module (a JSON line for each declaration), fail.tsv and changed.tsv.
/// A proof takes long if it has more than LARGE nodes, or if its item took more than DEAR steps to translate.
/// f on each of todo, in chunks that don't depend on the number of threads.
/// The largest first, so that none is left for the end; the rest in order, for the caches.
/// The module of each public name of the base.
/// The size of the item's value; 0 if it has none.
const DEAR: u64 = 300_000;
const LARGE: usize = 3000;
fn by_size(todo: &mut Vec<ItemId>) {
fn each(threads: usize, todo: &[ItemId], deep: bool, open: Option<&'static Set<ItemId>>, f: impl Fn(&mut Tr, usize) + Sync) {
fn module_of(i: ItemId) -> u32 { decl(level::item_mask(i).0).module }
fn scan_base(dir: &std::path::Path, module: &str, m: &mut Map<String, String>) {
fn size(i: ItemId) -> usize { match decl(level::item_mask(i).0).kind { Kind::Thm(v) | Kind::Def(v, _) | Kind::Opaque(v) => env().size(v), _ => 0 } }
pub fn main(args: &[String]) {
use crate::base;
use crate::decl::*;
use crate::env::*;
use crate::items;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::print;
use crate::prune::*;
use crate::tr::*;
use crate::util::*;
use std::io::Write;
use std::sync::{Mutex, OnceLock};
}
}
}
}
