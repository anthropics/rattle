




                                crate::rec::before(t, &mut s);
                                if length(&other) < length(&best) { best = other }
                                let mut s = d.slots[k2].clone();
                                let other = crate::pretty::fields(&mut t.l.o, &s, &none, &of);
                                let s = crate::note::readable(t, &s);
                                s.body = Body::Term(r); t.rline(&mut s); s.unfolding.sort();
                                t.l.rlines.insert(s.name.clone(), l);
                            best = crate::pretty::fields(&mut t.l.o, &s, &none, &of);
                            crate::rec::before(t, &mut s);
                            Err(f) => eprintln!("readable {}: {} {}", s.name, f.kind, f.msg),
                            for (r, l) in t.l.ralts.remove(&s.name).unwrap_or_default() {
                            if length(&other) < length(&best) { best = other }
                            if length(&other) < length(&best) { best = other }
                            let bare = Slot { body: d.slots[k2].body.clone(), unfolding: d.slots[k2].unfolding.clone(), ..s.clone() };
                            let mut s = d.slots[k2].clone();
                            let other = crate::pretty::fields(&mut t.l.o, &bare, &none, &of);
                            let other = crate::pretty::fields(&mut t.l.o, &s, &none, &of);
                            let s = crate::note::readable(t, &s);
                            Ok((r, m)) => { if show_only.as_deref() == Some(show(c)) { println!("{}\n{}{}\n", r.sig, r.body, r.term) } more.push_str(&m) }
                            s = crate::note::readable(t, &from);
                            }
                        // A decompiled proof that is longer than the exact one gives way to the exact one in notation, if that is shorter.
                        // A form that stands where antt refuses it gives way to its lemma.
                        // And without notation, where that spoils the sharing.
                        crate::rec::before(t, &mut s);
                        if !e.term.is_empty() && best.as_ref().map_or(true, |r| r.0.term.len() > with_cut) {
                        if best.is_err() && !e.term.is_empty() { best = crate::pretty::fields(&mut t.l.o, &Slot { body: Body::Hole, kind: "thm", unfolding: vec![], ..s.clone() }, &none, &of) }
                        if let (Some(&r), false) = (t.l.rterms.get(&s.name), holes.contains(&s.name)) { s.body = Body::Term(r); t.rline(&mut s); s.unfolding.sort() }
                        if let (Some(l), true) = (crate::note::fixity_line(&s.name), crate::note::row(c).is_some()) { more.push_str(",\"pre\":"); print::quote(&l, &mut more) }
                        if matches!(d.slots[k2].body, Body::Term(_)) && t.l.rterms.contains_key(&s.name) {
                        if t.l.rterms.contains_key(&s.name) && !e.term.is_empty() && best.as_ref().map_or(true, |r| r.0.term.len() > with_cut) {
                        let from = s;
                        let length = |r: &Result<(print::Emitted, String), Fail>| r.as_ref().map_or(usize::MAX, |a| a.0.term.len() + crate::dec_arith::helpers(&a.0.term_uses));
                        let mut best = crate::pretty::fields(&mut t.l.o, &s, &none, &of);
                        let mut s = crate::note::readable(t, &from);
                        let mut s = d.slots[k2].clone();
                        match best {
                        while { let (n, r) = (t.l.rec.banned.len(), std::mem::take(&mut t.l.o.refused)); t.l.rec.banned.extend(r); t.l.rec.banned.len() > n } {
                        }
                        }
                        }
                        }
                        }
                    declared.push(e.name.clone()); declared.extend(e.names.iter().filter(|n| **n != e.name).cloned());
                    for x in xs { let e = g.entry(x).or_insert((0, (size, k))); *e = (e.0 + 1, e.1.min((size, k))) }
                    if g == 0 && !exact {
                    if globals(&u.o, *b, s).iter().chain(&globals(&u.o, s.result, s)).all(at_hand) { entries.add(x, crate::closed::Entry { levels: s.levels.join(", "), after }, &u.o, *b) }
                    if let Some(u) = named.remove(&e.name) { e.term_uses = u }
                    if piece { cut += e.sig.len() + e.term.len() }
                    if show_only.as_deref() == Some(show(c)) { println!("{}\n{}{}\n", e.sig, e.body, e.term) }
                    if table::on() { written.extend(e.uses.iter().chain(&e.term_uses).filter(|n| !table::present(n)).cloned()) }
                    let (s, Body::Term(b)) = (&u.slots[k], &u.slots[k].body) else { unreachable!() };
                    let (xs, size) = { let u = units[k].lock().unwrap(); (crate::closed::found(&u, stop), u.o.nodes.len()) };
                    let after = names.iter().filter_map(|g| owner.get(g)).copied().max_by_key(|i| place[i]);
                    let at_hand = |g: &String| owner.get(g).map_or_else(|| table::present(g) || fixed.contains_key(g) || base::twin_home(g).is_some(), |i| after.is_some_and(|a| place[i] <= place[&a]));
                    let mut g = sum.lock().unwrap();
                    let mut more = String::new();
                    let piece = d.slots[k2].kind == "aux" && d.slots[k2].binders.is_empty() && !t.l.rterms.contains_key(&e.name);
                    let Some(names) = u.settle(k) else { continue };
                    let with_cut = e.term.len() + if d.slots[k2].kind == "thm" && !e.lean.is_empty() { cut } else { 0 };
                    lines.push(print::json(&e, range, &of, &more))
                    names.push(e.name.clone());
                    t.types_use(e.uses.iter().chain(&e.term_uses));
                    }
                // lemmas that nothing names
                clock(false);
                crate::dec::IDLE.set(true);
                crate::split::translate(t, items[k], true);
                d.slots.retain(|s| s.kind != "data" || base::twin_home(&s.name).is_none());
                d.slots.retain(|s| stays(s) || named.contains(&s.name));
                deps.sort(); deps.dedup();
                for (k, &x) in xs.iter().enumerate() {
                for (s, &x) in u.slots.iter_mut().zip(&xs) { s.name = crate::closed::name(x) }
                for s in &mut d.slots { *s = t.with_types(s) }
                for s in d.slots.iter().rev() { if stays(s) || named.contains(&s.name) { for a in parts(s) { named.extend(globals(&t.l.o, a, s)) } } }
                if exact { d.slots[k2] = t.with_types(&d.slots[k2]) }
                if let Ok(e) = e { names.push(e.name.clone()); lines.push(print::json(&e, decl(c).range.unwrap_or((0, 0)), &of, "")) }
                if let Ok(mut e) = e {
                if ready { match lines[k].1 { Some(i) => &mut texts.get_mut(&i).unwrap().lines, None => &mut closed }.push(lines[k].2.clone()); continue }
                if std::mem::replace(&mut done[k], true) { continue }
                j += n;
                k2 += n;
                let (sh, mut seen) = (crate::closed::shapes(&u.o), Set::default());
                let _ = res[k].set((items[k], u, xs, t.l.used.iter().copied().collect::<Vec<_>>()));
                let e = one(&d.slots[k2..k2 + n]).or_else(|f| { d.fail = Some(f); d.slots[k2].body = Body::Hole; d.slots[k2].abbrev = false; one(&d.slots[k2..k2 + n]) });
                let e = one(&ss[j..j + n]).or_else(|f| { fail = Some(f); ss[j].body = Body::Hole; ss[j].abbrev = false; one(&ss[j..j + n]) });
                let g = d.slots[k2].mutual;
                let g = ss[j].mutual;
                let hash = |s: &Slot| if let Body::Term(b) = s.body { sh[b as usize].0 } else { 0 };
                let lacking = t.l.used.iter().filter(|u| !base::is_base(u.0) && { let n = base::item_name(u.0, u.1); written.contains(&n) && !table::present(&n) }).map(|u| u.0).collect();
                let mut deps: Vec<ItemId> = t.l.used.iter().map(|u| u.0).filter(|&u| u != i).collect();
                let mut named: Set<String> = Set::default();
                let mut u = crate::trim::Unit { o: std::mem::take(&mut t.l.o), slots: std::mem::take(&mut d.slots), unfolds: unfolds.clone(), steps };
                let mut u = Unit { o: std::mem::take(&mut t.l.o), slots, unfolds: vec![], steps: 0 };
                let n = if g == 0 { 1 } else { d.slots[k2..].iter().take_while(|s| s.mutual == g).count() };
                let n = if g == 0 { 1 } else { ss[j..].iter().take_while(|s| s.mutual == g).count() };
                let one = |ss: &[Slot]| attempt(|| if g == 0 { print::emit(&t.l.o, &ss[0], &opts) } else { print::emit_mutual(&t.l.o, &ss.iter().collect::<Vec<_>>(), &opts) });
                let one = |ss: &[Slot]| attempt(|| if g == 0 { print::emit(o, &ss[0], &opts) } else { print::emit_mutual(o, &ss.iter().collect::<Vec<_>>(), &opts) });
                let parts = |s: &Slot| { let mut v: Vec<A> = s.binders.iter().map(|b| b.ty).chain([s.result]).collect(); match &s.body { Body::Term(b) => v.push(*b), Body::Record(f) => v.extend(f.iter().map(|x| x.2)), Body::Data { ctors, .. } => v.extend(ctors.iter().map(|x| x.1)), _ => {} } v };
                let parts = |s: &Slot| { let mut v: Vec<A> = s.binders.iter().map(|b| b.ty).chain([s.result]).collect(); match &s.body { Body::Term(b) => v.push(*b), Body::Record(f) => v.extend(f.iter().map(|x| x.2)), Body::Data { ctors, .. } => v.extend(ctors.iter().map(|x| x.1)), _ => {} } v };
                let slots = t.closed_slots();
                let stays = |s: &Slot| s.kind != "aux" || !exact && crate::names::names().is_found(&s.name);
                let steps = t.cx.k.steps;
                let sum: Mutex<Map<u64, (u32, (usize, usize))>> = Default::default();
                let written: Set<String> = d.slots.iter().flat_map(|s| parts(s).into_iter().flat_map(|a| globals(&t.l.o, a, s)).collect::<Vec<_>>()).chain(unfolds.iter().flatten().cloned()).collect();
                let xs: Vec<u64> = u.slots.iter().map(hash).collect();
                None => by_module.entry(module_of(i)).or_default().push(i),
                parallel(threads, all.len(), || (), |_, k| {
                renew(t);
                return Text { unit: Mutex::new(Some((u, t.l.used.iter().copied().collect()))), deps, lacking, extra: d.extra_needs, fail: d.fail, micros: start.elapsed().as_micros() as u64, ..Default::default() };
                running.lock().unwrap().remove(&i);
                Some(&d) => { stack.push((i, k + 1)); if module_of(d) == module_of(i) && seen.insert(d) { stack.push((d, 0)) } }
                stack.extend(lines[k].2.match_indices("closed-").filter_map(|(i, _)| at.get(lines[k].2.get(i..i + 19)?)).map(|&j| (j, false)));
                stack.push((k, true));
                sum.into_inner().unwrap()
                t.types_use(written.iter());
                u.rebuild(&dropped);
                u.rebuild(&Map::default());
                u.slots.retain(|s| set.get(&hash(s)).is_some_and(|e| e.1.1 == from[k]) && seen.insert(hash(s)));
                }
                }
                });
            (lines, names, fail)
            *kinds.entry(x.kind).or_default() += 1;
            *room += size;
            .unwrap_or_else(|f| Text { fail: Some(f), ..Default::default() })
            // A theorem that is shut is three items for antt's kernel, each with the statement; one that is open is one.
            // for each term: in how many slots, and the smallest item that has it
            // the exact text of the lemmas that split.rs has cut out of the proof
            // The names of binders are those that were met first, so a readable text begins afresh.
            [s.name.clone()].into_iter().chain(match &s.body { Body::Data { ctors, .. } => ctors.iter().map(|c| c.0.clone()).collect(), _ => vec![] }).map(move |n| (n, i))
            clock(false);
            clock(true);
            clock(true);
            crate::dec::IDLE.set(exact);
            d.slots.retain(|s| !table::present(&s.name));
            d.slots.retain(|s| s.kind != "data" || base::twin_home(&s.name).is_none());
            defined = res.into_iter().map(|x| x.into_inner().unwrap()).collect();
            deps.sort(); deps.dedup();
            each(threads, &items, true, Some(open), |t, k| {
            each(threads, &new, false, Some(open), |t, k| { renew(t); let d = t.translate(new[k], false); for s in &d.slots { crate::pretty::register(&t.l.o, s) } });
            each(threads, &todo, false, Some(open), |t, k| { renew(t); running.lock().unwrap().insert(todo[k], (std::time::Instant::now(), "register")); clock(true); let d = t.translate(todo[k], false); for s in &d.slots { clock_for(5); if let Err(f) = attempt(|| crate::pretty::register(&t.l.o, s)) { eprintln!("register {}: {} {}", s.name, f.kind, f.msg) } } clock(false); running.lock().unwrap().remove(&todo[k]); });
            eprintln!("{} closed terms repeat, {} get names ({:.1} s)", set.len(), entries.by_hash.len(), t0.elapsed().as_secs_f64());
            eprintln!("{} items need a sealed definition", rows.len());
            for &(u, part) in &t.l.used { if base::row(u, part).is_some() { continue } here.insert(base::item_name(u, part), crate::names::module_of(u)); }
            for (_, u, xs, _) in &mut defined {
            for (x, l) in xs.iter().zip(emit(i, &mut u, &used).0) { if let Some(e) = entries.by_hash.get(x) { lines.push((*x, e.after, l)) } }
            for _ in 0..2 { let hits = tally(&|x| set.contains_key(&x)); set.retain(|x, _| hits.get(x).is_some_and(|e| e.0 * 2 >= least)) }
            for i in out { own.remove(&i); }
            for l in u.slots.iter_mut().map(|s| &mut s.unfolding).chain(&mut u.unfolds) { l.retain(|x| !free.contains(x)) }
            for s in &d.slots { if s.kind == "aux" { crate::pretty::register(&t.l.o, s) } }
            for s in ss.iter_mut() { if let (Body::Term(b), "thm" | "aux" | "opaque", true) = (&s.body, s.kind, s.unfolding.is_empty() && s.mutual == 0 && !s.instance && !shown(i)) { s.abbrev |= u.steps <= DEAR && o.dag_size(&[*b]) <= LARGE } }
            g.0.push((todo[k], if table::has(todo[k]) { Default::default() } else { (d.sig_needs, d.data_needs) }));
            g.1.extend(t.l.used.iter().map(|u| u.0));
            if !entries.by_hash.is_empty() && !shown(all[k]) { u.name_closed(&entries, all[k]) }
            if !exact { let (o, s) = (t.open, std::mem::take(&mut t.shapes)); *t = Tr::new(); (t.open, t.shapes) = (o, s) } else { renew(t) }
            if !proofs { for s in &mut d.slots { if let (Body::Term(b), "thm" | "aux", 0) = (&s.body, s.kind, s.mutual) { holes.insert(s.name.clone()); named.insert(s.name.clone(), globals(&t.l.o, *b, s)); (s.body, s.kind) = (Body::Hole, "thm"); s.unfolding.clear() } } }
            if !seen.insert(r) { continue }
            if !table::held() { wanted.extend(order.iter().filter(|&&i| !table::has(i) && !table::library_module(module_of(i)))) }
            if base::open_module(&here) { m.insert(name.into(), here.clone()); }
            if bytes > 1_500_000 { eprintln!("  large: {} {bytes} bytes, {} Lean nodes, {} AnTT nodes, {} variables", level::show_item(i), match decl(c).kind { Kind::Thm(v) | Kind::Def(v, _) => env().size(v), _ => 0 }, t.l.o.nodes.len(), t.l.o.vars.len()) }
            if call.1 as usize != s.binders.len() || call.2.split(", ").any(|l| l.contains(' ') || l.starts_with(|c: char| c.is_ascii_digit())) { continue }
            if count[id] != 1 || !show(c).rsplit('.').next().unwrap().starts_with("_proof_") || decl(c).range.is_some() { continue }
            if d.fail.is_some_and(|f| f.kind == "hard-data") && !table::has(todo[k]) { hard.lock().unwrap().push(level::item_mask(todo[k]).0) }
            if out.is_empty() { break }
            if size > LARGE || u.steps > DEAR || *room + size + own > if units[user].0.slots[call.3].kind == "thm" && own <= LARGE { LARGE } else { 4 * LARGE } { continue }
            if table::on() {
            if w[..k].iter().any(|x| !["instance", "pattern", "unfoldable", "abbrev", "axiom"].contains(x)) { continue }
            if waits {
            let (c, own) = (level::item_mask(i).0, crate::names::module_of(i));
            let (c, s, u) = (level::item_mask(all[k]).0, slot(id as u32), &units[k].0);
            let (items, res): (Vec<ItemId>, Vec<OnceLock<_>>) = (from.iter().map(|&k| all[k]).collect(), from.iter().map(|_| OnceLock::new()).collect());
            let (mut declared, mut written): (Vec<String>, Set<String>) = Default::default();
            let (mut k2, mut cut) = (0, 0);
            let (mut lines, mut names) = (vec![], vec![]);
            let (mut lines, mut names, mut fail, mut j) = (vec![], vec![], None, 0);
            let (mut named, mut holes): (Map<String, Vec<String>>, Set<String>) = Default::default();
            let (o, ss, unfolds) = (&u.o, &mut u.slots, &u.unfolds);
            let (room, own) = (grown.entry((user, call.3)).or_default(), units[user].0.size(call.3));
            let (s, i) = (slot(s as u32), all[k]);
            let (user, call) = from[&(id as u32)];
            let _ = res[k].set(emit(all[k], &mut u, &heres[k]));
            let _ = std::fs::create_dir_all(out);
            let again: Vec<String> = t.names.iter().filter(|n| crate::names::names().is_found(n) && !found.insert(n.to_string())).cloned().collect();
            let bytes: usize = lines.iter().map(|l: &String| l.len()).sum();
            let c = level::item_mask(i).0;
            let d = t.translate(todo[k], false);
            let fail_name = base::item_name(i, "main");
            let from: Vec<usize> = set.values().map(|e| e.1.1).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
            let has = |v: &[ItemId]| v.iter().filter(|x| left.contains(x)).map(|&x| level::show_item(x)).collect::<Vec<_>>().join(",");
            let here: Map<String, String> = used.iter().filter(|u| base::row(u.0, u.1).is_none()).map(|u| (base::item_name(u.0, u.1), crate::names::module_of(u.0))).collect();
            let inner = more.get(&k).cloned().unwrap_or_default();
            let lacking = t.l.used.iter().filter(|u| table::on() && !base::is_base(u.0) && written.contains(&base::item_name(u.0, u.1))).map(|u| u.0).collect();
            let mut d = crate::split::translate(t, i, deep);
            let mut deps: Vec<ItemId> = t.l.used.iter().map(|u| u.0).filter(|&u| u != i).collect();
            let mut g = res.lock().unwrap();
            let mut here: Map<String, String> = Map::default();
            let mut set = tally(&|_| false);
            let mut stack = vec![(k, false)];
            let mut stack = vec![(r, 0)];
            let mut u = units[k].lock().unwrap();
            let name = match w.get(k + 1) { Some(&"from" | &"use" | &"mod") | None => continue, Some(&"data" | &"record" | &"ruleset") => w[k + 2], Some(x) => x };
            let new: Vec<ItemId> = order.iter().copied().filter(|&i| registered.insert(i)).collect();
            let none = |k: u32| unfolds[k as usize].clone();
            let none = |k: u32| unfolds[k as usize].clone();
            let of = |n: &str| if table::present(n) { "ml.@lib".to_string() } else { base::twin_home(n).map(String::from).or_else(|| here.get(n).or(fixed.get(n)).cloned()).or_else(|| crate::names::names().home(n)).unwrap_or(own.clone()) };
            let of = |n: &str| if table::present(n) { "ml.@lib".to_string() } else { base::twin_home(n).map(String::from).or_else(|| here.get(n).or(fixed.get(n)).or(homes.get(n)).cloned()).or_else(|| crate::names::names().home(n)).unwrap_or(own.clone()) };
            let opts = print::Opts::new(&none);
            let opts = print::Opts::new(&none);
            let out: Vec<ItemId> = own.iter().copied().filter(|i| needs[i].1.iter().any(shut)).collect();
            let own = crate::names::module_of(i);
            let place: Map<ItemId, (u32, usize)> = files(&order, &|i| &texts[&i].deps).iter().flat_map(|(&m, is)| is.iter().enumerate().map(move |(k, &i)| (i, (m, k)))).collect();
            let range = decl(c).range.unwrap_or((0, 0));
            let rows: Vec<String> = order.iter().filter_map(|i| { let n = needs.get(i)?; let (a, b) = (has(&n.0), if open.contains(i) { has(&n.1) } else { String::new() }); (!a.is_empty() || !b.is_empty()).then(|| format!("{}\t{a}\t{b}\n", level::show_item(*i))) }).collect();
            let shut = |j: &ItemId| !own.contains(j) && base::row(*j, "main").map_or(table::open(*j) != Some(true), |r| r.open == "unfoldable");
            let Some(k) = w.iter().take(4).position(|&x| x == "pub") else { continue };
            let Some(size) = u.movable(j).map(|x| x + grown.get(&(k, j)).unwrap_or(&0)) else { continue };
            let start = std::time::Instant::now();
            let t = texts.get_mut(i).unwrap();
            let tally = |stop: &(dyn Fn(u64) -> bool + Sync)| {
            let u = &mut u.get_mut().unwrap().0;
            let unfolds = t.l.split.unfolds.clone();
            let used = first_pass(&todo, &mut needs);
            let w: Vec<&str> = l.split_whitespace().collect();
            match deps(i).get(k) {
            moved.insert(&s.name, (k, j)); more.entry(user).or_default().extend([&[k], &inner[..]].concat());
            order.extend(&todo);
            renew(t);
            running.lock().unwrap().insert(i, (start, "print"));
            running.lock().unwrap().insert(i, (start, "term"));
            running.lock().unwrap().insert(todo[k], (std::time::Instant::now(), "needs"));
            running.lock().unwrap().remove(&i);
            running.lock().unwrap().remove(&todo[k]);
            set.retain(|_, e| e.0 >= least);
            std::fs::write(format!("{out}/unsealed.tsv"), rows.concat()).unwrap();
            t.begin_types();
            t.lines.retain(|l| !again.iter().any(|n| l[9..].strip_prefix(n.as_str()).is_some_and(|r| r.starts_with('"'))));
            t.names.retain(|n| !again.contains(n)); t.declared.retain(|n| !again.contains(n));
            Text { unit: Default::default(), lines, names, declared, deps, lacking, extra: d.extra_needs, fail: d.fail, micros: start.elapsed().as_micros() as u64 }
            todo = more(used, &mut known);
            todo.retain(|i| wanted.contains(i));
            u.analyze(&mut dropped, shown(all[k]));
            u.name_closed(&entries, ItemId::MAX);
            while j < ss.len() {
            while k2 < d.slots.len() {
            while let Some((i, k)) = stack.pop() { match texts[&i].deps.get(k) { Some(&d) => { stack.push((i, k + 1)); if seen.insert(d) { stack.push((d, 0)) } } None => all.push(i) } }
            while let Some((k, ready)) = stack.pop() {
            writeln!(f, "{}\t{}\t{}\t{fail_name}", level::show_item(i), x.kind, x.msg.replace(['\n', '\t'], " ").chars().take(400).collect::<String>()).unwrap()
            }
            }
            }
            }
            }
            }
            }
            });
            };
        &*Box::leak(Box::new(open))
        (entries, least) = (crate::closed::Entries::default(), crate::closed::PLACES);
        // A name that became open after its user was translated leaves the unfolding line.
        // A name that has become open does no harm on an unfolding line, so only its own text is made again.
        // A proof that Lean took out of a definition goes back, if it has one call, whose arguments are distinct variables.
        // Closed terms that stand in many slots get names.
        // Of the theorems, only those that the roots, a definition or an instance need are written.
        // OPEN.txt: what all of Mathlib opens, so that what is open doesn't depend on the roots
        // the fields of a derived instance, so that it meets the instance that it was derived from
        // The slots that are written, with the names in them.
        /// A proof takes long if it has more nodes than this, or if its item took more steps to translate.
        all.retain(|i| texts[i].unit.lock().unwrap().is_some());
        attempt(|| one_item(t, i, true)).or_else(|f| { eprintln!("item {}: {} {}", level::show_item(i), f.kind, f.msg); attempt(|| one_item(t, i, false)).map(|mut x| { x.fail = Some(f); x }) })
        by_size(&mut todo);
        const DEAR: u64 = 300_000;
        const LARGE: usize = 3000;
        crate::paths::FOUND.write().unwrap().extend(new);
        crate::pretty::REGISTERED.store(true, std::sync::atomic::Ordering::Relaxed);
        drop((moved, ids));
        each(threads, &again, true, Some(open), |t, k| { let _ = res[k].set(safe(t, again[k])); });
        each(threads, &todo, true, Some(open), |t, k| { let _ = res[k].set(safe(t, todo[k])); });
        each(threads, todo, false, None, |t, k| {
        env().modules.iter().take(first).filter(|m| ms.as_ref().is_none_or(|p| p.split(',').any(|p| m.name.starts_with(p)))).flat_map(|m| m.decls.iter().copied()).filter(|&c| !crate::dec_arith::predicts(c)).filter(|c| !env().twinned.contains_key(c) && !incidental(*c) && (!support(*c) || decl(*c).proj.is_some())).collect()
        eprintln!("{} declarations lose unused codes, {} auxiliary proofs replace their one call, {} theorems aren't needed ({:.1} s)", dropped.len(), moved.len(), live.iter().filter(|&&x| !x).count(), t0.elapsed().as_secs_f64());
        eprintln!("{} definitions may be open", v.len());
        eprintln!("{} items, {} unfold everywhere ({marked} by Lean's attributes) ({:.1} s)", order.len(), open.len(), t0.elapsed().as_secs_f64());
        eprintln!("{} more are repaired", new.len());
        eprintln!("{} of Lean's auxiliary items are named by nothing", n - order.len());
        for &r in &order {
        for (&i, s) in running.lock().unwrap().iter() { if s.0.elapsed().as_secs() > 15 { eprintln!("  running {} s: {} ({})", s.0.elapsed().as_secs(), level::show_item(i), s.1) } }
        for (i, mut u, xs, used) in defined {
        for (id, &(k, j)) in slots.iter().enumerate() {
        for (k, c) in calls.iter().enumerate() { for x in c.get().unwrap() { if live[ids[&*units[k].0.slots[x.3].name] as usize] { count[x.0 as usize] += 1; from.insert(x.0, (k, x)); } } }
        for (k, c) in calls.iter().enumerate() { for x in c.get().unwrap() { named.entry((k, x.3)).or_default().push(x.0) } }
        for (k, r) in res.into_iter().enumerate() { let (r, t) = (r.into_inner().unwrap(), texts.get_mut(&all[k]).unwrap()); (t.lines, t.names) = (r.0, r.1); if r.2.is_some() { t.fail = r.2 } }
        for (k, r) in res.into_iter().enumerate() { let r = r.into_inner().unwrap(); used.extend(&r.deps); lacking.extend(&r.lacking); needs.entry(todo[k]).or_default().0.extend(&r.extra); texts.insert(todo[k], r); }
        for (k, r) in res.into_iter().enumerate() { texts.insert(again[k], r.into_inner().unwrap()); }
        for (k, u) in units.iter_mut().enumerate() {
        for i in is {
        for i in is { for l in &texts[i].lines { writeln!(f, "{l}").unwrap() } }
        for i in lacking { if !todo.contains(&i) { todo.push(i) } }
        for k in 0..lines.len() {
        for l in std::fs::read_to_string(&p).unwrap().lines() {
        for n in &new { if crate::names::names().found(n.to_string()) == **n { let user = base::item_name(i, "main"); crate::names::names().name_found(n, if user.contains('◌') { "inst" } else { &user }) } }
        if !left.is_empty() {
        if !new.is_empty() { again.push(i) }
        if !seen.insert(r) { continue }
        if !table::on() {
        if !table::on() { *crate::stated::KNOWN.write().unwrap() = Some(order.iter().copied().collect()) }
        if a == NONE || !seen.insert(a) { continue }
        if is.iter().all(|i| texts[i].lines.is_empty()) { return }
        if let AN::Global(g, _) = o.n(a) { let g = o.text(g).trim_start_matches('\u{3}'); if !r.contains(g) && g != s.name && !matches!(g, "_" | "𝕀" | "𝔽") && !g.starts_with('\u{1}') { r.insert(g.into()); } }
        if let Some(x) = &texts[&i].fail {
        if new.is_empty() { break }
        if new.is_empty() { return new }
        if p.is_dir() { scan_base(&p, &format!("{module}.{n}"), m); continue }
        if table::on() {
        if table::on() { stack.retain(|&i| !table::has(i)); stack.extend(needs.values().flat_map(|n| &n.0)); stack.extend(order.iter().filter(|&&i| table::open(i) == Some(true))) }
        items::closure_of(&new, threads, &base::valueless).into_iter().filter(|&i| known.insert(i)).collect()
        items::closure_of(&roots, threads, &|i| base::is_base(i) || matches!(decl(level::item_mask(i).0).kind, Kind::Thm(_))).into_iter().filter(|&i| table::has(i)).collect()
        lacking.sort();
        lacking: Vec<ItemId>, extra: Vec<ItemId>, fail: Option<Fail>, micros: u64 }
        let (mut all, mut seen): (Vec<ItemId>, Set<ItemId>) = Default::default();
        let (mut count, mut from) = (vec![0u32; slots.len()], Map::default());
        let (mut entries, mut defined, least): (_, Vec<_>, _);
        let (mut moved, mut more, mut grown): (Map<&str, (usize, usize)>, Map<usize, Vec<usize>>, Map<(usize, usize), usize>) = Default::default();
        let (mut named, mut live): (Map<(usize, usize), Vec<u32>>, _) = (Map::default(), vec![false; slots.len()]);
        let (mut used, mut lacking): (Set<ItemId>, Set<ItemId>) = Default::default();
        let (p, n) = (e.path(), e.file_name().to_string_lossy().to_string());
        let (r, used) = res.into_inner().unwrap();
        let _ = print::PLAIN.set(slots.iter().map(|&(k, j)| (all[k], &units[k].0.slots[j])).filter(|x| x.1.kind == "thm" && !x.1.instance && x.1.mutual == 0 && !shown(x.0)).map(|x| x.1.name.clone()).collect());
        let _ = std::fs::write(format!("{out}/casts.tsv"), crate::names::names().casts());
        let again = close(&needs, &order);
        let at: Map<String, usize> = lines.iter().enumerate().map(|(k, m)| (crate::closed::name(m.0), k)).collect();
        let calls: Vec<OnceLock<Vec<(u32, u32, String, usize)>>> = all.iter().map(|_| OnceLock::new()).collect();
        let emit = |i: ItemId, u: &mut Unit, used: &[(ItemId, &'static str)]| {
        let free: Set<String> = units.iter_mut().flat_map(|u| u.get_mut().unwrap().0.slots.iter().filter(|s| s.abbrev && s.unfolding.is_empty()).map(|s| s.name.clone())).collect();
        let here = format!("{module}.{n}");
        let heres: Vec<Vec<(ItemId, &str)>> = (0..all.len()).map(|k| units[k].1.iter().chain(more.get(&k).iter().flat_map(|m| m.iter().flat_map(|&j| &units[j].1))).copied().collect()).collect();
        let homes: Map<String, String> = entries.by_hash.iter().map(|(&x, e)| (crate::closed::name(x), e.after.map_or("ml.Closed".into(), crate::names::module_of))).collect();
        let ids: Map<&str, u32> = (0..slots.len() as u32).map(|s| (&*slot(s).name, s)).collect();
        let is = &by_module[&mods[k]];
        let list = std::fs::read_to_string(format!("{based}/OPEN.txt")).unwrap_or_default();
        let list: Set<&str> = list.lines().collect();
        let m = &env().modules[mods[k] as usize];
        let made: Vec<OnceLock<Option<Unit>>> = all.iter().map(|_| OnceLock::new()).collect();
        let marked = stack.len();
        let ms = opt("-m");
        let mut done = vec![false; lines.len()];
        let mut dropped = Dropped::default();
        let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}/draft/{name}.jsonl")).unwrap());
        let mut found: Set<String> = Set::default();
        let mut fresh = todo.clone();
        let mut kept: Set<ItemId> = todo.iter().copied().collect();
        let mut lacking: Vec<ItemId> = lacking.into_iter().filter(|&i| wanted.insert(i)).collect();
        let mut left: Set<ItemId> = Set::default();
        let mut lines = vec![];
        let mut open: Set<ItemId> = Set::default();
        let mut own: Set<ItemId> = order.iter().copied().filter(|&i| { let d = decl(level::item_mask(i).0); !table::has(i) && !base::is_base(i) && matches!(d.kind, Kind::Def(..)) && d.red != Red::Irreducible }).collect();
        let mut stack = vec![(r, 0)];
        let mut stack: Vec<ItemId> = order.iter().copied().filter(|&i| open_by_mark(level::item_mask(i).0)).collect();
        let mut todo: Vec<ItemId> = order.iter().copied().filter(|&i| { let c = level::item_mask(i).0; !incidental(c) && (!support(c) || decl(c).proj.is_some()) }).chain(roots.iter().copied()).collect();
        let mut todo: Vec<u32> = (0..slots.len() as u32).filter(|&s| !matches!(slot(s).kind, "thm" | "aux") || slot(s).instance || shown(all[slots[s as usize].0]) && !slot(s).lean.is_empty()).collect();
        let mut units: Vec<_> = all.iter().map(|i| Mutex::new(texts[i].unit.lock().unwrap().take().unwrap())).collect();
        let mut v: Vec<&str> = open.iter().map(|&i| level::item_mask(i).0).filter(|&c| !open_by_mark(c)).map(show).collect();
        let mut v: Vec<&str> = order.iter().map(|&i| level::item_mask(i).0).filter(|c| own.contains(c)).map(show).collect();
        let n = order.len();
        let name = table::client_module(mods[k], &crate::names::names().module(&m.name));
        let new: Vec<&String> = texts[&i].names.iter().filter(|n| n.contains("-found_")).collect();
        let new: Vec<ItemId> = used.into_iter().filter(|i| !known.contains(i)).collect();
        let new: Vec<Name> = std::mem::take(&mut *hard.lock().unwrap()).into_iter().filter(|&c| !crate::paths::repaired(c)).collect();
        let owner: Map<String, ItemId> = slots.iter().enumerate().filter(|&(s, _)| live[s] && !moved.contains_key(&*slot(s as u32).name)).flat_map(|(s, &(k, _))| {
        let proves = |x: &str| ids.get(x).map_or(steps.contains(x), |&s| matches!(slot(s).kind, "thm" | "aux"));
        let res = Mutex::new((vec![], Set::default()));
        let res: Vec<OnceLock<(Vec<String>, Vec<String>, Option<Fail>)>> = all.iter().map(|_| OnceLock::new()).collect();
        let res: Vec<OnceLock<Text>> = again.iter().map(|_| OnceLock::new()).collect();
        let res: Vec<OnceLock<Text>> = todo.iter().map(|_| OnceLock::new()).collect();
        let shown = |i: ItemId| roots.contains(&i) || show(level::item_mask(i).0) == "Bridge.model";
        let slot = |s: u32| { let (k, j) = slots[s as usize]; &units[k].0.slots[j] };
        let slots: Vec<(usize, usize)> = units.iter().enumerate().flat_map(|(k, u)| (0..u.0.slots.len()).map(move |j| (k, j))).collect();
        let Some(n) = n.strip_suffix(".antt") else { continue };
        let steps: Set<&str> = fixed.iter().filter(|x| ["Aliases", "Cases", "Short", "Lemmas", "Explicit"].iter().any(|m| x.1.ends_with(m)) && !x.0.ends_with('ᵖ') && !x.0.contains("coded") && x.0 != "U-mk").map(|x| &**x.0).collect();
        let units: Vec<_> = units.into_iter().map(|u| u.into_inner().unwrap()).collect();
        let units: Vec<Mutex<Unit>> = units.into_iter().zip(made).map(|(u, m)| { let mut u = m.into_inner().unwrap().unwrap_or(u.0); u.slots.retain(|s| owner.contains_key(&s.name)); Mutex::new(u) }).collect();
        let used = first_pass(&order, &mut needs);
        lines.sort();
        loop {
        needs.extend(r);
        o.parts(o.n(a), |x| todo.push(x));
        open = again;
        order.extend(&todo);
        order.extend(&todo);
        order.retain(|i| kept.contains(i));
        parallel(threads, all.len(), || (), |_, k| units[k].lock().unwrap().0.rebuild(&dropped));
        parallel(threads, all.len(), || (), |_, k| {
        parallel(threads, all.len(), || (), |_, k| { let _ = calls[k].set(units[k].0.calls(&|_| true, &|x| ids.get(x).copied(), &proves)); });
        parallel(threads, all.len(), || (), |_, k| { let _ = made[k].set(more.get(&k).map(|_| units[k].0.with_bodies(&|x| moved.get(x).map(|&(k, j)| (&units[k].0, j))))); });
        return std::fs::write(p, v.join("\n") + "\n").unwrap();
        return std::fs::write(p, v.join("\n") + "\n").unwrap();
        slow.iter().take(5).map(|s| format!("{} {:.1} s", level::show_item(s.1), s.0 as f64 / 1e6)).collect::<Vec<_>>().join(", "));
        stack.extend(needs.values().flat_map(|n| &n.0));
        stack.extend(order.iter().filter(|&&i| env().own_open.contains(&level::item_mask(i).0)));
        stack.extend(order.iter().filter(|&&i| { let s = show(level::item_mask(i).0); list.contains(s) || crate::derive::element(level::item_mask(i).0) || s.rsplit('.').next().unwrap().starts_with("_aux_") }));
        std::thread::sleep(std::time::Duration::from_secs(20));
        todo = more(used, &mut known);
        todo = more(used.into_iter().collect(), &mut known);
        todo.extend(order.iter().filter(|i| texts.contains_key(i) && again.contains(i) && !open.contains(i)));
        use crate::trim::*;
        used.into_iter().collect()
        v.sort(); v.dedup();
        v.sort(); v.dedup();
        while !fresh.is_empty() { let used = first_pass(&fresh, &mut needs); fresh = more(used, &mut known); todo.extend(&fresh) }
        while !todo.is_empty() {
        while let Some((i, k)) = stack.pop() {
        while let Some(i) = stack.pop() { if table::open(i) == Some(true) { open.insert(i); } else if table::has(i) || sealed(level::item_mask(i).0) { left.insert(i); } else if open.insert(i) { if let Some(n) = needs.get(&i) { stack.extend(&n.1) } } }
        while let Some(i) = todo.pop() { if let Some(t) = texts.get(&i) { todo.extend(t.deps.iter().filter(|&&d| kept.insert(d))) } }
        while let Some(s) = todo.pop() { if !std::mem::replace(&mut live[s as usize], true) { todo.extend(named.get(&slots[s as usize]).into_iter().flatten()) } }
        writeln!(f, "{{\"module\":\"{name}\",\"lean_file\":\"{}.lean\",\"order\":{}}}", m.name.replace('.', "/"), mods[k]).unwrap();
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
        }).collect();
        });
        });
        };
    #[derive(Default)]
    // A lemma that goes by what it states belongs to the first item that has it, and is named after it.
    // deep: proofs are translated. With TR_NOPROOF they aren't printed, but still say what they name.
    // Pass 1: what signatures and bodies need. Items that the translation names beyond the closure join it.
    // Pass 2: the text.
    // The client's definitions whose bodies need nothing that stays shut.
    // The client's exact text waits until all is translated (trim.rs).
    // these are also written at Prop, though nothing may use them there
    // TR_EXACT: no readable text beside the exact one
    // What fails outside the translation goes without its proof, or is a failure of the item alone.
    base::load(&format!("{based}/NAMES.tsv"));
    by_module
    chunked(threads, todo.len(), |k| 500 + if deep { size(todo[k]) } else { 0 }, 15_000, || { let mut t = Tr::new(); t.open = open; t }, f)
    crate::inst::load(based);
    crate::kernel::set_open(open.iter().map(|&i| level::item_mask(i).0));
    crate::names::CLOSED.store(false, std::sync::atomic::Ordering::Relaxed);
    crate::names::CLOSED.store(true, std::sync::atomic::Ordering::Relaxed);
    crate::names::init(based);
    crate::note::init(open);
    crate::pretty::read_base(&[format!("{based}/src"), format!("{based}/notation")]);
    crate::rec::report();
    drop(f);
    eprintln!("translated ({:.1} s)", t0.elapsed().as_secs_f64());
    eprintln!("{} items to translate ({:.1} s)", order.len(), t0.elapsed().as_secs_f64());
    fixed.insert("◌≡◌".into(), "std.Path".into());
    for &i in &order {
    for &i in &order { if open.contains(&i) && !open_by_mark(level::item_mask(i).0) { writeln!(f, "{}", level::show_item(i)).unwrap() } }
    for &i in ms.into_iter().flat_map(|m| &by_module[m]) {
    for &r in order {
    for (n, m) in [("by_law", "Codes"), ("prf", "Prop"), ("Prf-out", "Prop"), ("≤_coded", "Notation"), ("<_coded", "Notation"), ("∣_coded", "Notation"), ("⊆_coded", "Notation"), ("⊂_coded", "Notation")] { fixed.insert(n.into(), format!("ml.Base.{m}")); }
    for (n, m) in crate::dec::FIXED { fixed.insert(n.to_string(), m.to_string()); }
    for c in items::all_constants() { for r in base::all(c) { if r.part != "fields" { fixed.insert(r.antt.clone(), r.module.clone()); } } }
    for e in std::fs::read_dir(dir).unwrap().flatten() {
    for is in by_module.values() {
    for n in ["Path", "Unit", "tt", "⊥", "¬◌", "∥◌∥₁", "𝕀", "_", "absurd", "IsProp", "IsSet", "∣◌∣₁", "squash₁"] { fixed.insert(n.into(), "Prim".into()); }
    for n in ["∀ᵖ", "∃ᵖ", "◌≡ᵖ◌", "◌∧ᵖ◌", "◌∨ᵖ◌", "◌↔ᵖ◌", "¬ᵖ◌", "⊤ᵖ", "⊥ᵖ"] { fixed.insert(n.into(), "ml.Base.Logic".into()); }
    for n in ["◌↔◌", "◌∨₁◌"] { fixed.insert(n.into(), "std.Logic".into()); }
    if !again.is_empty() {
    if !closed.is_empty() { std::fs::write(format!("{out}/draft/Closed.jsonl"), format!("{{\"module\":\"Closed\",\"lean_file\":\"\",\"order\":0}}\n{}\n", closed.join("\n"))).unwrap() }
    if !table::held() { for (m, ns) in crate::dec_arith::ADAPTER { for n in ns.split(' ') { fixed.insert(n.into(), format!("ml.SolverAdapter.{m}")); } } }
    if !table::on() {
    if !table::on() { table::write(&format!("{out}/interface.tsv"), &order.iter().filter(|&&i| !base::is_base(i)).map(|&i| (i, open.contains(&i), texts[&i].declared.clone())).collect::<Vec<_>>()) }
    if let Ok(p) = std::env::var("TR_OPEN_OUT") {
    if let Ok(p) = std::env::var("TR_OWN_OUT") {
    if table::held() { std::fs::write(format!("{out}/held.tsv"), sigs::table()).unwrap() }
    if table::on() { eprintln!("{} items in the library's table", table::items().len()) }
    if table::on() { order.retain(|i| texts.contains_key(i)); let have: Set<ItemId> = order.iter().copied().collect(); for t in texts.values_mut() { t.deps.retain(|d| have.contains(d)) } }
    if waits {
    let (mut by_module, mut seen): (Map<u32, Vec<ItemId>>, Set<ItemId>) = Default::default();
    let (mut ms, mut again): (Vec<&u32>, Vec<ItemId>) = (by_module.keys().collect(), vec![]);
    let (mut r, mut seen, mut todo): (Set<String>, Set<A>, Vec<A>) = (s.unfolding.iter().cloned().collect(), Set::default(), vec![b]);
    let (out, based) = (&args[0], &args[1]);
    let _ = std::fs::create_dir_all(out);
    let _ = std::fs::create_dir_all(out);
    let _ = std::fs::remove_dir_all(format!("{out}/draft"));
    let _ = std::fs::write(format!("{out}/casts.tsv"), crate::names::names().casts());
    let _ = std::fs::write(format!("{out}/labels.tsv"), crate::names::moved_labels());
    let _ = std::fs::write(format!("{out}/repaired.txt"), crate::paths::FOUND.read().unwrap().iter().map(|&c| format!("{}\n", show(c))).collect::<String>());
    let all = table::held() && opt("-r").is_none();
    let by_module = files(&order, &|i| &texts[&i].deps);
    let bytes: usize = texts.values().flat_map(|t| &t.lines).map(|l| l.len()).sum();
    let close = |needs: &Map<ItemId, (Vec<ItemId>, Vec<ItemId>)>, order: &[ItemId]| {
    let exact = std::env::var_os("TR_EXACT").is_some();
    let first: usize = opt("-n").map_or(usize::MAX, |n| n.parse().unwrap());
    let first_pass = |todo: &[ItemId], needs: &mut Map<ItemId, (Vec<ItemId>, Vec<ItemId>)>| -> Vec<ItemId> {
    let hard = Mutex::new(vec![]);
    let mods: Vec<u32> = by_module.keys().copied().collect();
    let more = ["Trunc.mk", "Trunc.ind", "Trunc.induction_on", "Trunc.nonempty", "Squash.mk", "Squash.ind"].iter().filter_map(|s| find(s)).filter(|c| roots.contains(c)).map(|c| level::item(c, 1));
    let more = |used: Vec<ItemId>, known: &mut Set<ItemId>| -> Vec<ItemId> {
    let mut closed: Vec<String> = vec![];
    let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}/fail.tsv")).unwrap());
    let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{out}/open.tsv")).unwrap());
    let mut fixed: Map<String, String> = Map::default();
    let mut kinds: Map<&str, u32> = Map::default();
    let mut known: Set<ItemId> = order.iter().copied().collect();
    let mut needs: Map<ItemId, (Vec<ItemId>, Vec<ItemId>)> = Map::default();
    let mut open: &'static Set<ItemId> = close(&needs, &order);
    let mut order = items::closure_of(&roots, threads, &base::valueless);
    let mut r: Vec<String> = r.into_iter().collect();
    let mut registered: Set<ItemId> = Set::default();
    let mut slow: Vec<(u64, ItemId)> = texts.iter().map(|(&i, t)| (t.micros, i)).collect();
    let mut texts: Map<ItemId, Text> = Map::default();
    let mut todo = order.clone();
    let mut wanted: Set<ItemId> = if !table::held() || all { roots.iter().copied().collect() } else {
    let one_item = |t: &mut Tr, i: ItemId, deep: bool| -> Text {
    let opt = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let proofs = std::env::var_os("TR_NOPROOF").is_none();
    let renew = |t: &mut Tr| if t.cx.nodes.len() > 20_000_000 { let o = t.open; *t = Tr::new(); t.open = o };
    let roots: Vec<ItemId> = if all { let mut v: Vec<ItemId> = table::kept().chain(sigs::roots()).collect(); v.sort(); v } else { roots.iter().copied().chain(more).collect() };
    let roots: Vec<ItemId> = if sigs::on() { sigs::roots() } else if let Some(r) = opt("-r").or(opt("--show")) { r.split(',').map(named).collect() } else {
    let running: &'static Mutex<Map<ItemId, (std::time::Instant, &str)>> = Box::leak(Default::default());
    let safe = |t: &mut Tr, i: ItemId| -> Text {
    let show_only = opt("--show");
    let t0 = std::time::Instant::now();
    let threads = items::threads();
    let waits = crate::cases::on() && !table::held();
    level::load_base(&format!("{based}/NAMES.tsv"));
    loop {
    ms.sort();
    parallel(threads, mods.len(), || (), |_, k| {
    println!("tr: {} items, {} MB, failures by kind {:?} (see fail.tsv), {:.1} s; slowest {}", order.len(), bytes >> 20, kinds, t0.elapsed().as_secs_f64(),
    r
    r.sort();
    scan_base(std::path::Path::new(&format!("{based}/src")), "ml", &mut fixed);
    slow.sort_by(|a, b| b.cmp(a));
    std::fs::create_dir_all(format!("{out}/draft")).unwrap();
    std::fs::write(format!("{out}/changed.tsv"), crate::decast::changed()).unwrap();
    std::thread::spawn(move || loop {
    struct Text { unit: Mutex<Option<(crate::trim::Unit, Vec<(ItemId, &'static str)>)>>, lines: Vec<String>, names: Vec<String>, declared: Vec<String>, deps: Vec<ItemId>, /// the items of which it names what the library lacks
    todo = order.clone();
    todo.sort_by_cached_key(|&i| std::cmp::Reverse(Some(size(i)).filter(|&s| s > 20_000)));
    while !todo.is_empty() {
    while let Some(a) = todo.pop() {
    }
    }
    }
    }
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
    };
    };
    };
    };
    };
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! tr run DUMP OUT BASE [-r ROOT,…] [-m MODULE-PREFIX,…] [-n FIRST-MODULES] [--show NAME]: the passes, and the drafts.
/// f on each of todo, in chunks that don't depend on the number of threads.
/// The files: in each module every item after what it names.
/// The largest first, so that none is left for the end; the rest in order, for the caches.
/// The names in a proof and on its unfolding line.
/// The size of the item's value; 0 if it has none.
fn by_size(todo: &mut Vec<ItemId>) {
fn each(threads: usize, todo: &[ItemId], deep: bool, open: Option<&'static Set<ItemId>>, f: impl Fn(&mut Tr, usize) + Sync) {
fn files<'a>(order: &[ItemId], deps: &dyn Fn(ItemId) -> &'a Vec<ItemId>) -> Map<u32, Vec<ItemId>> {
fn globals(o: &Out, b: A, s: &Slot) -> Vec<String> {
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
use crate::table;
use crate::tr::*;
use crate::util::*;
use std::io::Write;
use std::sync::{Mutex, OnceLock};
}
}
}
}
}
}
