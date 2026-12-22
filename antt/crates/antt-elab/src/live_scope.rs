



























































































































                                        || &*self.taken[self.floor + l] != "‹hidden›"
                                        || self.reserved[l].is_some()
                                        || self.writable[l]
                                        || Some(l) == claimant
                                    && !h2.chars().all(|c| c.is_ascii_digit())
                                    && !h2.chars().all(|c| c.is_ascii_digit())
                                    && &*h2 != "_"
                                    && &*h2 != "_"
                                    b.age = 0;
                                    b.age = 0;
                                    b.hint = h2;
                                    b.hint = h2;
                                    b.shadows.push((oh, oa));
                                    b.shadows.push((oh, oa));
                                    b.shadows.retain(|(s, _)| *s != oh && *s != h2);
                                    b.shadows.retain(|(s, _)| *s != oh && *s != h2);
                                    let (oh, oa) = (b.hint.clone(), b.age);
                                    let (oh, oa) = (b.hint.clone(), b.age);
                                    self.slots[l].b.proper
                                "restore did not return to the checkpoint, {what}"
                                "restore did not return to the checkpoint, {what}"
                                .collect()
                                .copied()
                                .filter(|&l| {
                                // (an alias re-names a written binder: the old name is shadowed)
                                // (an alias re-names a written binder: the old name is shadowed)
                                b
                                b
                                b
                                b
                                b
                                b.hidden = !b.hidden;
                                b.hidden = !b.hidden;
                                b.hidden = !b.hidden;
                                facts(&mut rng)
                                facts2(&mut rng, &hints)
                                facts2(&mut rng, &hints)
                                if h2 != b.hint
                                if h2 != b.hint
                                let h2: Arc<str> = Arc::from(hints[rng.below(hints.len())]);
                                let h2: Arc<str> = Arc::from(hints[rng.below(hints.len())]);
                                let mut b = s.facts(l);
                                let mut b = s.facts(l);
                                let mut b = s.facts(l);
                                let mut b = s.facts(l);
                                let mut b = s.facts(l);
                                snap,
                                snap,
                                snapshot(&s),
                                snapshot(&s),
                                {
                                {
                                }
                                }
                                })
                            && let Some(i) = e.iter().position(|k| *k == key)
                            );
                            );
                            assert_eq!(
                            assert_eq!(
                            assert_eq!(snapshot(&s), snap, "restore, {what}");
                            break;
                            cps.push((s.checkpoint(), snapshot(&s)));
                            cps.push((s.checkpoint(), snapshot(&s)));
                            e.swap_remove(i);
                            held_at = s.depth();
                            let b = if rng.coin(3) {
                            let b = if rng.coin(3) {
                            let b = if rng.coin(3) {
                            let l = rng.below(s.depth());
                            let l = rng.below(s.depth());
                            let l = rng.below(s.depth());
                            s.assign(l, &b);
                            s.assign(l, &b);
                            s.assign(l, &b);
                            s.hold(Arc::from(name));
                            s.pop();
                            s.pop();
                            s.pop();
                            s.restore(m);
                            s.restore(m);
                            s.restore(m);
                            s.truncate(rng.below(s.depth() + 1));
                            s.truncate(rng.below(s.depth() + 1));
                            shown_by.insert(l, s.clone());
                            v.iter()
                            w = true;
                            } else if rng.coin(2) && s.facts(l).written {
                            } else if rng.coin(2) && s.facts(l).written {
                            } else {
                            } else {
                            } else {
                            };
                            };
                            };
                        "whether a written binder holds {f}, {what}"
                        && !global2(f)
                        && (0..s.depth()).any(|l| writable[l] && display[l] == *f)
                        &format!("seed {seed} pop after batch globals {globals:?}"),
                        &global2,
                        &levels,
                        &s,
                        .collect::<Vec<_>>()
                        .get(&h)
                        .map(|l| format!("{:?}", s.slots[l].b))
                        .map(|v| {
                        .unwrap_or_default()
                        add(p, &mut work);
                        exts.entry(Arc::from(p)).or_default().push(key.clone());
                        fixed.push(f);
                        held(f),
                        if !batched {
                        if !batched {
                        if !batched {
                        if !batched {
                        if let Some((m, snap)) = cps.pop() {
                        if let Some((m, snap)) = cps.pop() {
                        if let Some((m, snap)) = cps.pop() {
                        if let Some(e) = exts.get_mut(p)
                        if name != "_" && plain {
                        if s.depth() > 0 && !batched {
                        if s.depth() > 0 && !batched {
                        if s.depth() > 0 {
                        if s.depth() > 0 {
                        if s.depth() > 0 {
                        if s.depth() > held_at {
                        if wins(s, *a) {
                        let b = facts(&mut rng);
                        let b = facts2(&mut rng, &hints);
                        let b = facts2(&mut rng, &hints);
                        let name = hints[rng.below(hints.len())];
                        let plain = s.slots.iter().all(|slot| slot.b.shadows.is_empty());
                        next.push(Arc::from(p));
                        s.hidden_by_a_written_binder(f),
                        s.push(&b);
                        s.push(&b);
                        s.push(&b);
                        {
                        |n: &str| kept(n) && (global(n) || made(n) || n != &*display[l]);
                        }
                        }
                        }
                        }
                        }
                        }
                        }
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
                     {late:?}\n facts {:?}",
                    "binder {l} is writable by an own item's name and does not display it after {what}\n facts {facts:?}"
                    "binder {l}'s name {nm} untracked after {what}"
                    "binder {l}'s name {nm} untracked after {what}"
                    "derived flags moved across a print, {what}"
                    "names DURING a print differ from the rule, {what}\n fixed {fixed:?} late \
                    "newest claimant of {k} below {below} after {what}"
                    "{name} reads as {base} with {k}"
                    "{}:{}{}{}",
                    "{}:{}{}{}{}",
                    && taken.held_by_a_level_alone(levels.len(), &display[l]) =>
                    &format!("seed {seed} end of batch globals {globals:?}"),
                    &global2,
                    &levels,
                    &s,
                    (0..s.depth())
                    (s.own)(f)
                    (s.writable.clone(), s.reserved.clone()),
                    );
                    );
                    *e = (age, l);
                    *giving.entry(k).or_default() += 1;
                    .collect();
                    .collect();
                    .filter(|&l| !s.shown(l) && rng.coin(3))
                    .filter(|&l| !s.shown(l))
                    .holder(&h)
                    .is_some_and(|p| p < self.floor || !here.contains(&(p - self.floor)));
                    .taken
                    .then(|| shown_as.clone());
                    0 | 1 | 2 => {
                    0 | 1 | 2 => {
                    0..=4 => {
                    10 => {
                    11 if rng.coin(2) => {
                    3 | 4 => {
                    3 | 4 => {
                    5 => {
                    5 => {
                    5 => {
                    6 => {
                    6 => {
                    6 | 7 => {
                    7 | 8 => {
                    7 | 8 => {
                    8 | 9 => cps.push((s.checkpoint(), snapshot(&s))),
                    _ => {
                    _ => {
                    _ => {}
                    add(&n, &mut work);
                    add(e, &mut work);
                    add(p, &mut work);
                    assert_eq!(
                    assert_eq!(s.name(l), first[l], "level {l} in two prints, {what}");
                    b.hint,
                    b.hint,
                    base.is_empty() || handed(name).iter().any(|p| p == base),
                    best = Some((*a, l, false));
                    check_scope(&g, &levels, &s, &format!("seed {seed} pop after batch"));
                    check_scope(&g, &levels, &s, &what);
                    check_scope2(
                    check_scope2(&levels, &global2, &s, &what);
                    claim.get(name).is_some_and(|&(a, cl)| cl == l && a == age)
                    continue;
                    display[l].clone()
                    flags_before,
                    for (s, a) in older {
                    format!("print seed {seed} step {step} globals {globals:?} hints {hints:?}");
                    got,
                    if !fixed.contains(&f) {
                    if &*b.hint == "f" { "a" } else { "" }
                    if *p != *h && self.live(p) {
                    if b.hidden { "h" } else { "" },
                    if b.hidden { "h" } else { "" },
                    if b.proper { "p" } else { "" },
                    if b.proper { "p" } else { "" },
                    if b.written { "w" } else { "" },
                    if b.written { "w" } else { "" },
                    if self.live(p) && !seen.contains_key(p) {
                    let but_its_own =
                    let claimant = self.newest_claimant(&h, self.slots.len()).map(|(l, _)| l);
                    let exts = &mut self.extensions;
                    let exts = &mut self.extensions;
                    let f: Arc<str> = Arc::from(FIXED[rng.below(FIXED.len())]);
                    let mut older: Vec<&(Arc<str>, u64)> = b.shadows.iter().collect();
                    LiveScope::fresh_in(&taken, &but_its_own, &display[l])
                    name, &*display[l],
                    names.push(cur.clone());
                    Names::suffixed(&base, used.map_or(1, |v| v.iter().max().unwrap() + 1))
                    next.push(n.clone());
                    older.sort_by_key(|x| std::cmp::Reverse(x.1));
                    s.newest_claimant(k, below),
                    s.newest_claimant_by_scan(k, below),
                    s.pop();
                    s.pop();
                    s.taken.holder(nm) == Some(s.floor + l),
                    s.taken.holder(nm) == Some(s.floor + l),
                    s.taken.reserve(f);
                    self.by_hint
                    self.claims.remove(&key);
                    self.contested.insert(key, ());
                    self.contested.remove(&key);
                    self.taken.reserve_quiet(w);
                    self.taken.unreserve_quiet(&r);
                    self.taken.unreserve_quiet(&r);
                    Self::prefixes(&key.clone(), &mut |p| {
                    Self::prefixes(&key.clone(), &mut |p| {
                    sfx.entry(b.to_string()).or_default().push(k);
                    touched.push(k);
                    w = true;
                    want,
                    want.entry(k).or_default().insert(c);
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                !b.hidden && (writable[l] || b.proper)
                !b.hidden && (writable[l] || b.proper)
                !s.own_or_held(name) || (s.writable(l) && name == &*display[l]),
                "binder {l} displays the own item's name {name} and is not writable by it after {what}\n facts {facts:?}"
                "by_hint[{k}] (extra) after {what}"
                "by_hint[{k}] after {what}"
                "writable/shown({l}) after {what}\n facts {facts:?}"
                "writable/shown({l}) after {what}\n facts {facts:?}"
                && !global(&display[l])
                && !levels.contains(&display[l])
                && (s.own)(&display[l])
                && let Some(exts) = self.extensions.get(&h)
                &levels,
                &mut names,
                (!b.hidden && (self.writable[l] || b.proper) && (self.global)(shown_as))
                (_, used) => {
                (later.than(depth), &written),
                (None, _) => base.clone(),
                (OWN2.iter().enumerate()).any(|(i, o)| omask >> i & 1 == 1 && *o == n)
                (OWN2.iter().enumerate()).any(|(i, o)| omask >> i & 1 == 1 && *o == n)
                (s.writable(l), s.shown(l)),
                (s.writable(l), s.shown(l)),
                (writable[l], shown[l]),
                (writable[l], shown[l]),
                )
                )
                );
                );
                );
                );
                );
                );
                );
                );
                *v,
                *v,
                .0
                .any(|l| listed[l] && !self.written_by(l, &self.taken[self.floor + l]));
                .as_ref()
                .chain(Self::keys(b))
                .collect(),
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .enumerate()
                .enumerate()
                .filter(|(i, _)| gmask >> i & 1 == 1)
                .filter(|(i, _)| gmask >> i & 1 == 1)
                .filter(|(k, _)| *k == h)
                .filter(|n| &**n != "‹hidden›")
                .flat_map(|(k, c)| std::iter::repeat_n(k, c as usize))
                .get(&(i - floor))
                .in_a_text_that_binds(bound2(omask.wrapping_mul(omask | 1) >> 7));
                .in_a_text_that_binds(bound2(omask.wrapping_mul(omask | 1) >> 7));
                .into_iter()
                .iter()
                .iter()
                .iter()
                .map(|&l| self.taken[self.floor + l].clone())
                .map(|(_, g)| *g)
                .map(|(_, g)| *g)
                .map(|(_, ls)| ls.clone());
                .map(|i| HINTS2[(start + i * 7) % HINTS2.len()])
                .map(|l| format!("{:?}", s.slots[l].b))
                .unwrap_or(&slots[i - floor].b.hint);
                .wrapping_add(1442695040888963407);
                .wrapping_mul(6364136223846793005)
                // (a namesake that holds no name and can take none — shadowed, not proper, not
                // (which of them a written binder holds, worked out from the facts and held to the code's answer)
                // (with those that the print mentions, every unshown binder outside the innermost of them)
                // a print: reserve some fixed names, touch, name some unshown levels late, compare,
                // and popping after a batch still gives the rule's names
                // and popping after a batch still gives the rule's names
                // calls each binder that both name by the same name
                // its names newest first: the first that won its spelling
                // roll back, and expect the scope exactly as before
                // the claimant — is left out: thousands of shadowed `let x` cost nothing)
                // THE PROPERTY: a print that mentions other unnamed binders, with the same fixed names kept,
                0 => {
                1 => {
                1 => {
                2 => {
                _ => 0,
                _ => 0,
                _ => {}
                _ => {}
                again.set(true);
                assert!(
                assert!(
                assert!(
                assert!(handed(&made).iter().any(|p| p == name), "{made} of {name}");
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(
                assert_eq!(&*n[h], &*b, "holder({b}) after {what}");
                assert_eq!(snapshot(&s), before, "the print did not roll back, {what}");
                b.written = false;
                best = Some((b.age, l, true));
                Box::new(|_: &str| false),
                Box::new(|n: &str| n == "f"),
                break;
                break;
                break;
                by.entry(LiveScope::key(&b.hint)).or_default().push(l);
                by.get(k).cloned().unwrap_or_default(),
                check_own_names(&levels, &global2, &s, &what);
                check_scope(&g, &levels, &s, &format!("seed {seed} end of batch"));
                check_scope2(
                check_scope2(&levels, &global2, &s, &what);
                consider(&b.hint, b.age);
                consider(s, *a);
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                cps.retain(|(m, _)| m.depth <= depth);
                cps.retain(|(m, _)| m.depth <= depth);
                cps.retain(|(m, _)| m.depth <= depth);
                crate::message::antt_syntax::term(&term)
                decided[l] = nm.to_string();
                display[l] = name;
                ext.entry(Arc::from(p)).or_default().push(k.clone())
                faces_bear: self.faces_bear,
                false => (s.bound)(n),
                false => bound(n),
                false => LiveScope::fresh_in(&taken, &kept, &display[l]),
                false => names.reserve(&fixed[i]),
                false => self.candidates(&h, &held),
                first.pop();
                for &l in unshown.iter().filter(|&&l| l < both) {
                for (k, c) in s.claims_of(l) {
                for _ in 0..rng.below(4) {
                for e in exts {
                for f in &fixed {
                for f in &fixed {
                format!(
                format!(
                found_again: &self.found_again,
                held_at = held_at.min(s.depth());
                hidden.push(name.clone());
                hints.extend(new_keys);
                hints.extend(old_keys);
                if !b.is_empty() && k < 1 << 63 {
                if !batched {
                if !batched {
                if !touched.contains(&k) {
                if &**n == "‹hidden›" {
                if *base == **h {
                if *cur != h {
                if age > e.0 {
                if let Some(r) = self.reserved[l].take() {
                if let Some(r) = self.reserved[l].take() {
                if let Some(w) = &want {
                if n != h && self.by_hint.get(&n).is_some_and(|v| !v.is_empty()) {
                if self.by_hint.get(n).is_some_and(|v| !v.is_empty()) && !seen.contains_key(n) {
                if self.live(p) {
                if Self::key(s) == *key && best.is_none_or(|(ba, _, _)| *a > ba) {
                if set.is_empty() {
                if wins(&b.hint, b.age) {
                k += 1;
                ks.push(k);
                late.sort_unstable();
                let (want, _, _) = oracle_print(&levels, &global2, &s, &fixed, &late);
                let (writable, display) = surface_resolution(&s);
                let b = &s.slots[l].b;
                let b = &s.slots[l].b;
                let b = &s.slots[l].b;
                let b = &s.slots[l].b;
                let before = snapshot(&s);
                let both = late.last().min(other.last()).map_or(0, |l| l + 1);
                let depth = s.depth();
                let depth = s.depth();
                let depth = s.depth();
                let e = claim.entry(name.clone()).or_insert((0, l));
                let first: Vec<String> = got;
                let fixed: Vec<Arc<str>> = fixed.iter().filter(|f| !held(f)).cloned().collect();
                let flags_before = (s.writable.clone(), s.reserved.clone());
                let got: Vec<String> = (0..s.depth()).map(|l| s.name(l).to_string()).collect();
                let held = |f: &Arc<str>| {
                let kept = |n: &str| kept(n) || off(n) || (*display[l] != *n && (s.bound)(n));
                let late: Vec<usize> = (0..late.last().map_or(0, |l| l + 1))
                let made = Names::suffixed(name, k);
                let mark = s.taken.mark();
                let mut fixed: Vec<Arc<str>> = Vec::new();
                let mut late: Vec<usize> = (0..s.depth())
                let n: Arc<str> = Arc::from(n);
                let name = self.fresh_for(&self.slots[l].b);
                let named_from = s.taken.mark();
                let new_keys = Self::keys(&s.b);
                let nm = LiveScope::fresh_in(&taken, &kept, &display[l]);
                let off = |n: &str| s.gives_way(l) && *LiveScope::key(&display[l]) == *n;
                let old_keys = Self::keys(&self.slots[l].b);
                let op = rng.below(10);
                let other: Vec<usize> = (unshown.iter().copied()).filter(|_| rng.coin(2)).collect();
                let term = p.term_under(names, floor, hidden, written, t);
                let unshown: Vec<usize> = (0..s.depth()).filter(|&l| !s.shown(l)).collect();
                let waits = names.contains(&plain) || kept(&plain);
                let what =
                let what = format!("seed {seed} step {step} globals {globals:?}");
                let what = format!("seed {seed} step {step}");
                let wins = |name: &Arc<str>, age: u64| {
                levels.push(l);
                levels.push(l);
                listed,
                lv.clone()
                lv.clone()
                match op {
                match rng.below(10) {
                match rng.below(12) {
                names.push(cur);
                names.push(self.taken[self.floor + pushed].clone());
                None => {
                order.push(l);
                order.push(l);
                pushed += 1;
                reserved.push(display[l].clone());
                return hint.clone();
                return if waits { names[i].clone() } else { plain };
                return names[i].clone();
                return print(self, listed);
                s.after_rollback(&fixed);
                s.begin_batch();
                s.begin_batch();
                s.by_hint.get(k).cloned().unwrap_or_default(),
                s.end_batch();
                s.end_batch();
                s.name_late(&late, 0);
                s.name_late(&other, 0);
                s.taken.rollback(mark);
                s.taken.rollback(named_from);
                s.touch(&fixed);
                seen.insert(n.clone(), ());
                self.assign(l, &b);
                self.enter(l);
                self.floor,
                self.leave(l);
                self.lost.push(l);
                self.reserved[l] = want;
                self.slots[l] = s;
                self.taken.rename(self.floor + l, name);
                Self::prefixes(&n, &mut |p| {
                Self::prefixes(n, &mut |p| {
                set.remove(&claim);
                slots.push((*a, l, sh.clone()));
                slots.push((b.age, l, b.hint.clone()));
                slots: &self.slots,
                Some(ls) => ls,
                Some(p) if !b.hidden && key == b.hint && !self.plain_kept(&key) => p,
                Some(p) if owned_before && !self.slots[p].b.hidden && !self.plain_kept(&hint) => p,
                t,
                taken.push(display[l].clone());
                taken.push(nm.clone());
                true => b.gives_way && !b.written,
                true => hidden.push(fixed[i].clone()),
                true => s.gives_way(l),
                true => Vec::new(),
                true => {
                true if !global(&display[l])
                under_a_face: &self.under_a_face,
                v.pop();
                v.remove(i);
                vec![Arc::from("ℓ"), Arc::from("x4")]
                Vec::new()
                Vec::new()
                Vec::new()
                while s.depth() > 2 {
                while s.depth() > 2 {
                work.push(n);
                writable: &self.writable,
                writable[l] = true;
                {
                || (slots[lvl].b.shadows.iter()).any(|(written, _)| **written == *name))
                || here.iter().any(|&l| self.gives_way(l))
                || self
                || self.taken_outside(&h)
                || text.ends_with(antt_text::print::CUT_MARKER)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                });
                };
                };
             levels {levels:?}\n reserved {:?}\n writable {:?}\n table {:?}\n by_hint {:?}",
            !blank && rng.coin(5)
            !matches!(self.slots[lvl].b.record, Some(TypeHead::Whole(..))),
            !rng.coin(1)
            "a whole type is told again"
            "a_b'", "a_b3",
            "a_new_name_reading_into_another_base_is_followed",
            "names differ from the old rule after {what}\n facts {facts:?}\n levels {levels:?}"
            "names differ from the stated rule after {what}\n facts {facts:?}\n \
            "slots vs names after {what}"
            "writable again after the claimant was re-assigned"
            "x", "x'", "x3", "n", "fst", "x1", "y''", "x13", "f", "x''", "n'", "xs", "x4", "x5",
            && (*slots[lvl].b.hint == *name
            &[],
            &s,
            &|_: &str| false,
            (0..n).map(|l| sc.name(l).to_string()).collect(),
            (0..s.depth())
            (n.strip_prefix('y')).is_some_and(|k| k.parse().is_ok_and(|k: u32| k < 2000))
            (names, self.later(held, &[]))
            (self.next() % (n as u64)) as usize
            ));
            );
            );
            );
            );
            );
            );
            *taken.entry(t.to_string()).or_default() += 1;
            .and_then(|(l, is_hint)| is_hint.then_some(l))
            .chain((0..2 * n).filter(|&l| shown[l % n] && !writable[l % n]))
            .chain(s.claims.sorted().map(|(k, _)| k.clone()))
            .chain(sfx.keys().cloned())
            .chain(taken.keys().cloned())
            .claims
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
            .filter(|&l| shown[l] && writable[l])
            .filter(|&l| unnamed(self, l))
            .filter_map(|l| s.reserved[l].clone())
            .filter_map(|l| s.reserved[l].clone())
            .find(|&&(_, std::cmp::Reverse(l), _)| l < below)
            .find(|(k, c)| *c > giving.get(k).copied().unwrap_or(0))
            .get(key)
            .get(key)?
            .is_some();
            .iter()
            .map(|&(_, std::cmp::Reverse(l), is_hint)| (l, is_hint))
            .map(|(k, v)| (k.clone(), v.clone()))
            .map(|l| format!("{:?}", s.slots[l].b))
            .map(|l| shown[l].then(|| g.terms().name(&display[l])))
            .map(|l| {
            .map(|l| {
            .map(|l| {
            .map(|l| {
            .map(|shown| shown.expect("every request was shown"))
            .map(|v| v[v.partition_point(|&x| x < from)..].to_vec())
            .map_or(0, |(k, _)| k);
            .max()
            .plain_owned(&Self::key(&self.slots[lvl].b.hint))
            .rev()
            .rev()
            .sorted()
            .unwrap_or_default()
            .with_level_names(levels.to_vec());
            // ("f" plays the global: a binder so named is told apart from it)
            // (`base` itself, free here but kept, is followed by suffix `k`, not `k + 1`)
            // (A line tells something more only of a binder that the reader does not write by its name ([`Known`]'s `written`). Where there is none, the texts would
            // (an own item's name is not reserved: the binder that is writable by it takes it)
            // (an own item's name is this binder's to take only if it is the very name that the binder is writable
            // (by the name it is DISPLAYED by: a shadowed spelling when it is writable by one)
            // (Cut in the record, or by `antt check` when it shows the record. A host that shows less of a text whole may cut a line that tells: `report::TextRoom` says
            // (definitions are written but not proper: the stated-rule test below generates them)
            // (each drawn by itself, so that any two names of the pool meet in some seeds, however long the pool is)
            // (not written: the rule decides it after all its namesakes — it alone moves)
            // (own items' names, some of them globals' or level parameters' too)
            // (own items' names, some of them globals' or level parameters' too)
            // (the depth at which a name was last held: only a restore goes below it)
            // (the union, in the rule's order: the reached family may stand before or after the
            // a random global set and a random hint sub-vocabulary (small vocabularies collide
            // are, or extend
            // by: a suffix that it is given instead, `n'` for an `n` that is kept from it, is no such name)
            // come out the same.)
            // counts toward that suffix and is decided in order with these: taken along
            // more)
            // name belongs to something else), every live spelling that reads as h plus a suffix
            // ones already decided)
            // so.)
            // the hint's live prefixes (its being taken or freed moves their suffix count)
            // the names these binders display now, and could take next: the live spellings they
            // when some binder here takes a SUFFIXED name (more than the one owner, or the plain
            add(&Self::key(s), &mut work);
            age,
            age: 0,
            age: 0,
            age: 0,
            age: 0,
            age: 0,
            age: 0,
            applied_only,
            applied_only: false,
            applied_only: false,
            applied_only: false,
            applied_only: false,
            applied_only: false,
            applied_only: false,
            asked.set(asked.get() + 1);
            assert!(
            assert!(depth <= self.slots.len(), "a term deeper than its scope");
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(got, want, "extensions[{p}] after {what}");
            assert_eq!(got, want, "suffix multiset of {b} after {what}");
            assert_eq!(n.contains(&b), count > 0, "contains({b}) after {what}");
            assert_eq!(n.count_of(&b), count, "taken count of {b} after {what}");
            assert_eq!(n.fresh(Arc::from(&*b)), fresh, "fresh({b}) after {what}");
            b.age = self.next_age;
            b.age = self.next_age;
            b.hint == *name && !(b.written || b.gives_way)
            b: b.clone(),
            batch.extend(names.iter().cloned());
            batch: None,
            binder.hint = format!("y{k}").into();
            bound: Box::new(|_| false),
            bound_runs: Default::default(),
            BTreeMap::new();
            by_hint: Map::default(),
            cand = names.fresh(Names::suffixed(&base, k));
            claims: Map::default(),
            contested: Map::default(),
            decided[l] = nm.to_string();
            depth: self.slots.len(),
            extensions: Map::default(),
            f(q);
            faces_bear: false,
            faces_bear: self.faces_bear,
            first.push(l);
            floor: taken.len(),
            for (s, a) in &b.shadows {
            for (s, a) in &b.shadows {
            for (sh, a) in &b.shadows {
            for below in 0..=s.depth() {
            for cur in &held {
            for k in [1, 2, 3, 10, 13] {
            for k in Self::keys(&self.slots[lvl].b)
            for n in &moved {
            for n in names {
            for step in 0..200 {
            for step in 0..steps {
            for step in 0..steps {
            found_again: &self.found_again,
            found_again: [].into(),
            given += 1;
            gives_way: false,
            gives_way: false,
            gives_way: false,
            gives_way: false,
            gives_way: false,
            gives_way: false,
            gives_way: rng.coin(2),
            global,
            got,
            got, want,
            got.sort_unstable();
            held: self.held.len(),
            held: Vec::new(),
            hidden: false,
            hidden: false,
            hidden: false,
            hidden: false,
            hidden: false,
            hidden: rng.coin(1),
            hidden: rng.coin(1),
            hint,
            hint,
            hint: Arc::from("f"),
            hint: Arc::from(h),
            hint: Arc::from(h),
            hint: Arc::from(h),
            hint: Arc::from(h),
            hints.dedup();
            hints.sort_unstable();
            if !ks.contains(&k) {
            if !seen.contains_key(n) {
            if !self.shown(l) {
            if !self.writable[l] && !b.hidden && b.proper {
            if !writable[l] && !s.slots[l].b.hidden {
            if &**nm != "_" && &**nm != "‹hidden›" {
            if &**nm != "_" && &**nm != "‹hidden›" {
            if &*cur != "‹hidden›" {
            if (here.len() >= 2 || (!here.is_empty() && plain_elsewhere))
            if *names[i] != *"‹hidden›" {
            if *sc.name(l) != *LiveScope::key(&display[l]) {
            if b.written && !b.hidden {
            if b.written && b.hint == name {
            if b.written && Self::key(&b.hint) == *key && best.is_none_or(|(a, _, _)| b.age > a) {
            if b.written {
            if b.written {
            if batched {
            if batched {
            if batched {
            if batched {
            if by.is_some() && !global(hint) && names.held_by_a_level_alone(floor, hint) {
            if cand != base {
            if decided[l] != "‹hidden›" {
            if first_turn && !writable[l] && nm != LiveScope::key(&display[l]) {
            if first_turn && by.is_none() {
            if l < n && !shown[l] {
            if l < self.slots.len() {
            if l >= below {
            if let Some(h) = n.holder(&b) {
            if let Some(set) = self.claims.get_mut(&key) {
            if levels.len() == before {
            if LiveScope::indexed(&s.slots[l].b) {
            if LiveScope::indexed(b) {
            if next.is_empty() {
            if q.is_empty() {
            if s.writable(l)
            if seen.insert(name.clone(), ()).is_some() {
            if self.hidden_by_a_written_binder(&f) {
            if self.kept(&name) {
            if shown[l] && &*display[l] == "f" && !reserved.contains(&display[l]) {
            if shown[l] && global(&display[l]) && !taken.contains(&display[l]) {
            if told {
            if v.last() == Some(&lvl) {
            if w {
            if want != self.reserved[l] {
            if written && !held.contains(name) {
            in_the_first_turn = in_the_first_turn.saturating_sub(1);
            instance: None,
            instance: None,
            instance: None,
            instance: None,
            instance: None,
            instance: None,
            instance: None,
            k += 1;
            k = self.past_the_bound(h, k);
            kind: crate::elab::LevelKind::Term,
            kind: crate::elab::LevelKind::Term,
            kind: crate::elab::LevelKind::Term,
            kind: crate::elab::LevelKind::Term,
            kind: crate::elab::LevelKind::Term,
            kind: crate::elab::LevelKind::Term,
            kind: crate::elab::LevelKind::Term,
            let (depth, t) = reqs[i];
            let (l, s) = self.slot_log.pop().expect("longer than the mark");
            let (more, seen2) = self.affected(&next, None);
            let (names, held) = self.prefix_table(p, depth, &[t]);
            let at = v.partition_point(|&x| x < lvl);
            let b = &s.slots[l].b;
            let b = &s.slots[l].b;
            let b = &self.slots[*l].b;
            let b = &self.slots[l].b;
            let b = &self.slots[l].b;
            let b = &self.slots[l].b;
            let b = &self.slots[l].b;
            let b = &self.slots[l].b;
            let b = &slots[i - floor].b;
            let base = Names::base_of(Arc::from(&*b));
            let batched = seed % 5 == 0;
            let batched = seed % 5 == 0;
            let before = levels.len();
            let by = writable[i - floor].then_some(&**hint);
            let count = taken.get(&b).copied().unwrap_or(0);
            let cur: Arc<str> = self.taken[self.floor + l].clone();
            let f: Arc<str> = fixed[i].clone();
            let first_turn = in_the_first_turn > 0;
            let for_another = |n: &str| match *plain == *n {
            let fresh = match (taken.get(&*base), sfx.get(&*base)) {
            let from = match self.owner_candidate(&hint, lvl) {
            let gl = globals.clone();
            let gl = globals.clone();
            let gl2 = globals.clone();
            let gl2 = globals.clone();
            let global = move |n: &str| gl.contains(&n);
            let global = move |n: &str| gl.contains(&n);
            let global2 = move |n: &str| gl2.contains(&n);
            let global2 = move |n: &str| gl2.contains(&n);
            let globals: Vec<&'static str> = GLOBALS2
            let globals: Vec<&'static str> = GLOBALS2
            let gmask = rng.next();
            let gmask = rng.next();
            let got: Vec<u64> = (n.suffixes_of(&b))
            let held: Vec<Arc<str>> = here
            let here: Vec<usize> = match restricted {
            let hint = shown_by
            let hints: Vec<&str> = (0..nh)
            let hints: Vec<&str> = (0..nh).map(|_| HINTS2[rng.below(HINTS2.len())]).collect();
            let k = Self::key(s);
            let kept = |n: &str| for_another(n) || global(n) || (own(n) && by != Some(n));
            let kept = |n: &str| kept(n) || made(n);
            let levels: Vec<Arc<str>> = if rng.coin(3) {
            let levels: Vec<Arc<str>> = if seed % 2 == 0 {
            let levels: Vec<Arc<str>> = if seed % 2 == 0 {
            let made = |n: &str| match *LiveScope::key(&display[l]) == *n {
            let moved = self.recompute(&levels);
            let mut b = self.facts(l);
            let mut consider = |name: &Arc<str>, age: u64| {
            let mut cps: Vec<(LiveMark, (Vec<Arc<str>>, Vec<String>))> = Vec::new();
            let mut cps: Vec<(LiveMark, (Vec<Arc<str>>, Vec<String>))> = Vec::new();
            let mut cps: Vec<(LiveMark, (Vec<Arc<str>>, Vec<String>))> = Vec::new();
            let mut fixed = Names::default();
            let mut got = s.extensions.get(p).cloned().unwrap_or_default();
            let mut held_at = 0;
            let mut names: Vec<Arc<str>> = match here.is_empty() {
            let mut next: Vec<Arc<str>> = Vec::new();
            let mut out: Vec<String> = Vec::new();
            let mut rng = Lcg(seed * 104729 + 7);
            let mut rng = Lcg(seed.wrapping_mul(15485863).wrapping_add(11));
            let mut rng = Lcg(seed.wrapping_mul(40503).wrapping_add(3));
            let mut s = LiveScope::new(
            let mut s = LiveScope::new(&levels, Box::new(global), Box::new(own))
            let mut s = LiveScope::new(&levels, Box::new(global), Box::new(own))
            let mut w = false;
            let mut want = sfx.get(&b).cloned().unwrap_or_default();
            let mut want = v.clone();
            let name = &self.taken[self.floor + l];
            let name = Names::suffixed(h, k);
            let name = s.name(l);
            let names: Vec<Arc<str>> = (0..fixed.len()).map(|i| fixed[i].clone()).collect();
            let nh = 2 + rng.below(10);
            let nh = 3 + rng.below(HINTS2.len() - 3);
            let nm = &s.taken[s.floor + l];
            let nm = &s.taken[s.floor + l];
            let nm = match writable[l] {
            let omask = rng.next();
            let omask = rng.next();
            let own = move |n: &str| {
            let own = move |n: &str| {
            let plain = Self::key(hint);
            let plain_elsewhere = self.kept(&h)
            let restricted = own
            let sc = p.scope(&hints, &first, &[], &reserved, &[]);
            let shown_as = shown_by.get(&l).unwrap_or(&b.hint);
            let start = rng.below(HINTS2.len());
            let steps = if batched { 40 } else { 150 };
            let steps = if batched { 40 } else { 150 };
            let told = (0..listed.len().min(self.slots.len()))
            let v = self.by_hint.entry(key.clone()).or_default();
            let want: Option<Arc<str>> =
            let written = Known {
            let written = listed.get(l) == Some(&true) || self.written_by(l, name);
            levels.dedup();
            levels.dedup();
            levels.dedup();
            levels.extend(here);
            levels.extend(more);
            levels.extend_from_slice(extra);
            levels.push(lvl);
            levels.sort_unstable();
            levels.sort_unstable();
            levels.sort_unstable();
            listed.fill(false);
            listed: &[],
            LiveScope::prefixes(k, &mut |p| {
            LiveScope::prefixes(name, &mut |p| out.push(p.to_string()));
            log: self.slot_log.len(),
            lost: self.lost.len(),
            lost: Vec::new(),
            lvl
            match self.hidden_by_a_written_binder(&fixed[i]) {
            match self.plain_owned(&key) {
            match v.len() {
            match v.len() {
            names.push(f);
            names.push(self.taken[self.floor + l].clone());
            Names::readings(n, &mut |base, k| {
            Names::readings(name, &mut |base, k| {
            Names::readings(t, &mut |b, k| {
            names_of(&s.taken),
            names_of(&s.taken),
            next.dedup();
            next.sort_unstable();
            next_age: 1,
            None => show(&mut self.taken, self.floor, (&self.held, &written)),
            out
            out.push((Self::key(&b.hint), (b.age, std::cmp::Reverse(lvl), true)));
            out.push((Self::key(s), (*a, std::cmp::Reverse(lvl), false)));
            out.push(name);
            out[i] = Some(show(
            own,
            p = q;
            p.collect_fixed_names(t, &mut fixed);
            p.collect_fixed_names_and_labels(t, &mut fixed, &mut labels);
            part_of: None,
            part_of: None,
            part_of: None,
            part_of: None,
            part_of: None,
            part_of: None,
            part_of: None,
            proper,
            proper: true,
            proper: true,
            proper: true,
            proper: true,
            proper: true,
            proper: written || (!blank && rng.coin(5)),
            record: None,
            record: None,
            record: None,
            record: None,
            record: None,
            record: None,
            record: None,
            reserved: Vec::new(),
            return *to;
            return k;
            return self.affected(seeds, None);
            return;
            return;
            return;
            return;
            return;
            s.by_hint.sorted().collect::<Vec<_>>()
            s.floor + s.slots.len(),
            s.log = now;
            s.push(&b("x"));
            s.push(&b("y", 0, &[]));
            s.push(&binder);
            s.reserved,
            s.taken.len(),
            s.writable(1),
            s.writable,
            scope.show_as_named(p, reqs, listed, |names, floor, (hidden, written), t| {
            seeds.push(shown_as);
            seen.absorb(seen2);
            self.0 = self
            self.0 >> 33
            self.after_rollback(&names);
            self.claims.entry(key).or_default().insert(claim);
            self.held.push(name.clone());
            self.leave_key(lvl, key);
            self.namesakes_from(&hint, from)
            self.next() % 8 < p_per_8
            self.next_age += 1;
            self.next_age += 1;
            self.pop();
            self.reserve_fixed(p, t, &mut labels);
            self.taken.reserve(&f);
            self.taken.unreserve_quiet(&r);
            self.taken.unreserve_quiet(&r);
            self.takes_facts(lvl, b);
            self.touch(names);
            self.touch(std::slice::from_ref(&name));
            self.touch_levels(&hints, &levels);
            self.writable[l] = w;
            Self::fresh_in(names, &kept, hint)
            Self::prefixes(&h, &mut |p| {
            settled: false,
            shadows: shadows.iter().map(|(n, a)| (Arc::from(*n), *a)).collect(),
            shadows: Vec::new(),
            shadows: Vec::new(),
            shadows: Vec::new(),
            shadows: Vec::new(),
            shadows: Vec::new(),
            shadows: Vec::new(),
            shown,
            slot_log: Vec::new(),
            slots: &self.slots,
            slots: self.slot_log.len(),
            slots: Vec::new(),
            Some((mut names, later)) => show(&mut names, self.floor, (later.than(depth), &written)),
            std::mem::swap(&mut self.slots[*lvl].b.record, record);
            taken,
            taken.push(f.clone());
            taken.push(lv.clone());
            taken.push(nm.clone());
            taken: self.taken.mark(),
            telescope: None,
            telescope: None,
            telescope: None,
            telescope: None,
            telescope: None,
            telescope: None,
            telescope: None,
            text.len() > crate::report::WHOLE_IN_TEXT
            to = runs.remove(&to).unwrap_or(to + 1);
            under_a_face: &self.under_a_face,
            under_a_face: Vec::new(),
            v.insert(at, lvl);
            Vec::new()
            waits: false,
            waits: false,
            waits: false,
            waits: false,
            waits: false,
            waits: false,
            waits: false,
            want,
            want.sort_unstable();
            want.sort_unstable_by(|x, y| y.cmp(x));
            while pushed < depth {
            writable,
            writable: &self.writable,
            writable: Vec::new(),
            written,
            written,
            written,
            written,
            written: true,
            written: true,
            written: true,
            {
            {
            {
            |n: &str| kept_off.as_deref() == Some(n) || (*b.hint != *n && (self.bound)(n));
            || LiveScope::written_by_in(self.slots, self.writable, lvl, name)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if let Ok(i) = v.binary_search(&lvl) {
            } else if own_is.as_deref() == Some(n) {
            } else {
            } else {
            } else {
            })
            })
            })
            })
            })
            });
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
            };
            };
            };
            };
            };
            };
            };
        !b.hidden && (self.owns_its_name(lvl) || b.proper)
        !name.contains('.') || hinted(Self::key(&Arc::from(name)))
        "1", "13", "1'", "1'3", "3'",
        "a_b''", "a_b3", "a_b4",
        "a_b3", "a_b'3", "a_b13", "a_b1",
        "f", "f'", "f3", "A", "x30", "x5", "3", "xs", "x3'", "x''3", "a_b", "a_b'", "a_b''",
        "f", "x'", "x3", "n", "y''", "A", "x13", "xs'", "a_b'", "a_b3",
        "x", "x'", "x''", "x3", "x1", "x13", "x2", "x0", "y", "y'", "n", "n'", "n''", "_", "x4",
        "x", "x'", "x''", "x3", "y", "n", "n'", "_", "x4", "f", "A", "x30", "x5", "a_b", "a_b'",
        "x◌", "x◌'", "x◌'3", "x◌'4", "x_3", // (numbers, and what they are primed to)
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self.hidden[self.levels.partition_point(|&l| l < depth)..]
        &self.taken[self.floor + lvl]
        (
        (
        (0..labels.len()).for_each(|i| names.reserve(&labels[i]));
        (0..labels.len()).for_each(|i| self.taken.reserve(&labels[i]));
        (0..n.len()).map(|i| n[i].clone()).collect()
        (binder.written, binder.proper, binder.hidden) = (true, true, false);
        (decided, shown, writable)
        (levels, seen)
        (names, hidden)
        (out.into_iter())
        (p < self.slots.len() && self.owns_its_name(p)).then_some(p)
        (self.own)(name) || self.held.iter().any(|it| **it == *name)
        (self.slots.get(lvl)).is_some_and(|slot| slot.b.instance == Some(true))
        (self.slots.iter()).rposition(|slot| slot.b.part_of.as_deref() == Some(part))
        (writable, display)
        )
        )
        );
        );
        );
        );
        );
        );
        // (a binder not written was decided after all its namesakes: none of them moves)
        // (a binder re-decided outside the indexes gives its name up: that spelling is touched)
        // (a binder that is writable by a level parameter's spelling has it from the start, in the parameter's place)
        // (a level itself is re-decided even when it just left the indexes)
        // (a print names a binder by the one name that the scope has settled for it, which is the name that its line shows)
        // (after a hole a number has a prime before it)
        // (Always, whoever else is spelled so. The printer counts on each label being taken once before it binds: only above that count does it ask whether
        // (each once, whatever the number of terms that hold it: the printer takes a spelling that is taken more
        // (facts built anew arrive with age 0 and stand for a NEW surface slot — an alias, a
        // (hinted, a global's, or taken outside the binders — a level parameter's name, one
        // (its own renames and everything recomputed since: `Names::pop` rolls back to its push)
        // (not through `kept`, which passes over a dotted hint that no index holds)
        // (the binders outside the next claimant stand only if the plain name was held by a
        // (the binders outside the previous claimant stand only if the plain name stays held by
        // (the labels are kept by now, and the context's binders have their names: this names the rest)
        // (the product never WRITES `_`)
        // (the quiet reservations the scope holds for shown binders named like a global)
        // (the restriction holds only while the own hint's family is alone in the closure: any
        // (then those of the others that get their hints if they come next)
        // (these twice: in their first turn only a hint that is free is taken)
        // `base` is taken), and one more each time the candidate is a kept name
        // `k`: the suffix to try, one past the highest that is counted on `base` (what `fresh` tries when
        // a SHOWN binder named like a global holds that name reserved (before anyone is decided,
        // a variable is hidden.)
        // a writable binder across the push: the claimant held it, and either keeps it — the new
        // and shadowed); a level is writable by the newest of ITS names that won its
        // as the rule has it): keep the reservations in step with the facts
        // at that age too; a fourth shadowing `x` twice at one age
        // binder is not written — or the new binder takes it; a hidden claimant holds nothing)
        // claimant and everything inside it: the invariant this derivation needs)
        // from here the names stand: nothing of the batch is undone by a pop, and later
        // from the newest claim down (`claims`): the first whose binder is below `below`,
        // it touches, the claimants and everything newer: the invariant this derivation needs)
        // its name is free again: of its namesakes the next candidate becomes writable by it;
        // level the name table no longer has
        // move; other hints its name touches, in full
        // nearly always the very newest
        // not written — and the claimant, not hidden, holds it now)
        // of its namesakes only the one that was writable by the name and those inside it can
        // often for one that may be hidden, and asks which positions hold it)
        // other hints its name touched, in full
        // other spelling decided with it can change what the binders outside the claimant see —
        // re-decisions are not logged (a batch-built scope is never restored)
        // reach (a family pushed past `x19` to `x23` meets a live `x2`); follow those
        // remap — even when the name repeats; facts copied from the scope carry their age)
        // reserved; not a name some binder merely displays: nothing is decided on that)
        // spelling — usually its current one, else an older one the surface scope still resolves
        // the binder leaves the indexes BEFORE anything is recomputed, so no closure reaches a
        // the highest suffix of h still in use once the movers give their names up
        // the indexes against the slots
        // the name it gives up (maybe not its hint: primed, or apart from a global)
        // the writable binder of each written name: the innermost one written it —
        // then the closure is taken again, unrestricted)
        // to a fixpoint: a name that moved may read into a live spelling the closure did not
        // to it — and is displayed by that name (every caller's `levels` keeps, for each hint
        // two levels claiming `x` at one age; a third with its own `x` and a shadowed `x`, both
        // who claims each spelling: the NEWEST slot among these binders' written names (current
        // writable binder — the popped one, or that claimant already when the popped binder was
        // writable unless hidden (every caller's `levels` keeps, for each hint it touches, the
        ];
        Arc::from("‹hidden›")
        assert!(
        assert!(
        assert!(!s.writable(1) && s.writable(3));
        assert!(!s.written_by(0, "f'") && !s.writable(0) && s.writable(1));
        assert!(asked.get() < 50 * 2000, "{} questions", asked.get());
        assert!(handed("a_b").is_empty() && handed("x3◌").is_empty());
        assert!(s.writable(1), "sole A writable");
        assert!(s.written_by(0, "f") && !s.writable(0) && s.shown(0));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(&*fresh, "x9223372036854775808'");
        assert_eq!((s.name(0), s.name(1)), ("f'", "f"));
        assert_eq!((s.name(0), s.name(1)), ("x''", "x"));
        assert_eq!((s.name(0), s.name(1), s.name(2)), ("x''", "x", "x4"));
        assert_eq!((s.name(1), s.name(3)), ("A''", "A'"));
        assert_eq!((s.name(12), s.name(13), s.name(14)), ("x", "x1'", "x1"));
        assert_eq!(handed("_a_b3"), ["_a_b"]);
        assert_eq!(handed("a_b'3"), ["a_b'", "a_b"]);
        assert_eq!(have, want, "claims after {what}");
        assert_eq!(s.name(0), "f");
        assert_eq!(s.name(0), "f'", "unwritten, it is kept off the own name");
        assert_eq!(s.name(0), "x");
        assert_eq!(s.name(1), "A'");
        assert_eq!(s.name(12), "x13");
        assert_eq!(s.name(3), "x3'");
        assert_eq!(s.newest_claimant(&x, 0), None);
        assert_eq!(s.newest_claimant(&x, 2), Some((0, false)));
        assert_eq!(s.newest_claimant(&x, 4), Some((0, true)));
        b.gives_way && !b.written
        b.written || b.proper || !b.shadows.is_empty()
        best.map(|(_, l, is_hint)| (l, is_hint))
        Box::new(move |n| (HINTS2.iter().enumerate()).any(|(i, h)| mask >> i & 1 == 1 && *h == n))
        cand
        check_claims(&s, "hand-built ties");
        check_claims(&s, "hand-built ties, outermost now shadows");
        check_claims(&s, "hand-built ties, two popped");
        check_claims(s, what);
        check_claims(s, what);
        check_names(&s.taken, &quiet, what);
        check_names(&s.taken, &quiet, what);
        check_own_names(levels, global, s, what);
        check_scope2(
        const FIXED: &[&str] = &[
        depth: usize,
        else {
        extra: &[usize],
        first.sort_by_key(|&l| !levels.contains(&display[l]));
        fixed: &[Arc<str>],
        fn below(&mut self, n: usize) -> usize {
        fn coin(&mut self, p_per_8: u64) -> bool {
        fn next(&mut self) -> u64 {
        for &(_, t) in reqs {
        for &l in extra {
        for &l in late {
        for &l in levels {
        for &l in levels {
        for &l in levels {
        for &l in levels.iter().rev() {
        for &l in self.by_hint.get(key)? {
        for &t in terms {
        for (_, l, name) in slots {
        for (k, v) in &by {
        for (k, v) in s.by_hint.sorted() {
        for (key, claim) in self.claims_of(lvl) {
        for (key, claim) in self.claims_of(lvl) {
        for (l, first_turn) in order.into_iter().map(|l| (l % n, l < n)) {
        for (lvl, b) in all {
        for (lvl, record) in records {
        for (p, v) in &ext {
        for (s, _) in &b.shadows {
        for (s, a) in &b.shadows {
        for _ in 0..13 {
        for _ in 0..4 {
        for b in asked
        for f in fixed {
        for i in 0..fixed.len() {
        for i in 0..fixed.len() {
        for i in order {
        for k in &keys {
        for k in 0..2000 {
        for k in by.keys() {
        for key in Self::keys(&self.slots[lvl].b) {
        for key in Self::keys(&self.slots[lvl].b) {
        for l in (0..n).filter(|&l| shown[l] && !writable[l]) {
        for l in (0..s.depth()).filter(|&l| &*s.taken[s.floor + l] != "‹hidden›") {
        for l in 0..depth {
        for l in 0..n {
        for l in 0..n {
        for l in 0..n {
        for l in 0..s.depth() {
        for l in 0..s.depth() {
        for l in 0..s.depth() {
        for l in 0..s.depth() {
        for l in 0..s.depth() {
        for l in 0..s.depth() {
        for l in 0..self.slots.len() {
        for l in from..=innermost {
        for l in written {
        for lv in levels {
        for n in held {
        for name in HINTS2.iter().chain(GLOBALS2).chain(OWN2) {
        for s in &mut self.slots {
        for s in seeds {
        for seed in 0..4000u64 {
        for seed in 0..500u64 {
        for seed in seed0..seed0 + seeds {
        for t in names_of(n).iter().chain(reserved) {
        from: usize,
        g: &antt_terms::Globals,
        global: &dyn Fn(&str) -> bool,
        global: &dyn Fn(&str) -> bool,
        global: &dyn Fn(&str) -> bool,
        global: &dyn Fn(&str) -> bool,
        global: Box<dyn Fn(&str) -> bool + 'g>,
        hidden.extend(held);
        hidden.extend(self.held.iter().cloned());
        hint: &Arc<str>,
        hinted.copied().filter(would).collect()
        if !extra.is_empty() {
        if !hints.is_empty() {
        if !is_bound(k) {
        if !self.held.contains(&name) {
        if !Self::indexed(&self.slots[lvl].b) {
        if !Self::indexed(&self.slots[lvl].b) {
        if &*shown_as != "‹hidden›" && shown_as != hint {
        if b.written && b.age == 0 {
        if b.written {
        if b.written {
        if let Some((_, to)) = runs.range(..=k).next_back().filter(|(_, to)| k < **to) {
        if let Some(batch) = &mut self.batch {
        if let Some(r) = self.reserved[lvl].take() {
        if let Some(r) = self.reserved[lvl].take() {
        if let Some(v) = self.by_hint.get_mut(&key) {
        if listed.contains(&true) && printed.iter().any(cut) {
        if own.is_some() && (again.get() || seen.len() > 1) {
        if self.settled {
        if self.settled {
        kept: &dyn Fn(&str) -> bool,
        ks
        late: &[usize],
        Later { levels, hidden }
        let (_, display) = surface_resolution(s);
        let (global, bound, writable) = (&self.global, &self.bound, &self.writable);
        let (mut fixed, mut labels) = (Names::default(), Names::default());
        let (mut levels, mut hidden) = (Vec::new(), Vec::new());
        let (mut levels, mut seen) = self.affected(&names, own);
        let (mut names, held) = self.prefix_table(p, 0, &terms);
        let (mut touched, mut levels) = (Vec::new(), Vec::new());
        let (seed0, seeds) = (0u64, 3000u64);
        let (want, shown, writable) = oracle(g, levels, s);
        let (want, shown, writable) = oracle2(levels, global, s);
        let (writable, display) = surface_resolution(s);
        let (writable, display) = surface_resolution(s);
        let again = std::cell::Cell::new(false);
        let asked = (HINTS.iter().chain(&["z", "x6", "‹hidden›"])).map(|b| b.to_string());
        let asked = std::cell::Cell::new(0);
        let b = &b;
        let b = &self.slots[lvl].b;
        let b = &self.slots[lvl].b;
        let b = &self.slots[lvl].b;
        let b = |h: &str, age: u64, shadows: &[(&str, u64)]| LiveBinder {
        let b = |h: &str, written: bool| LiveBinder {
        let b = |h: &str| LiveBinder {
        let base = Names::base_of(hint.clone());
        let blank = &*hint == "_";
        let blank = &*hint == "_";
        let bound = |n: &str| {
        let claims = self.claims.get(&Self::key(&name)).into_iter().flatten();
        let clear: Vec<usize> = levels.iter().map(|&l| floor + l).collect();
        let cut = |text: &String| {
        let f = |written: bool, applied_only: bool| LiveBinder {
        let facts: Vec<String> = (0..s.depth())
        let facts: Vec<String> = (0..s.depth())
        let facts: Vec<String> = (0..s.depth())
        let floor = self.floor;
        let for_another =
        let free = |level: &&Arc<str>| !first.iter().any(|&l| display[l] == **level);
        let fresh = LiveScope::fresh_in(&taken, &|name| name == "x", &"x".into());
        let from = if !b.written {
        let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
        let g: Vec<&str> = vec![];
        let global = move |n: &str| g.contains(&n);
        let global = |n: &str| n == "x'" || n == "x3";
        let got: Vec<String> = (0..s.depth()).map(|l| s.name(l).to_string()).collect();
        let got: Vec<String> = (0..s.depth()).map(|l| s.name(l).to_string()).collect();
        let handed = |name: &str| {
        let have: BTreeMap<Arc<str>, std::collections::BTreeSet<super::Claim>> = s
        let hint = Self::key(&self.slots[lvl].b.hint);
        let hint: Arc<str> = Arc::from(HINTS[rng.below(HINTS.len())]);
        let hint: Arc<str> = Arc::from(hints[rng.below(hints.len())]);
        let hinted = self.by_hint.get(&Self::key(name)).into_iter().flatten();
        let hinted = |key: Arc<str>| self.by_hint.get(&key).is_some_and(|v| !v.is_empty());
        let hints: Vec<Option<Name>> = (0..n)
        let is_bound = |k| (self.bound)(&Names::suffixed(h, k));
        let kept = |n: &str| for_another(n) || (self.global)(n) || self.own_or_held(n);
        let kept = |n: &str| global(n) || s.own_or_held(n);
        let kept_off = (b.gives_way && !b.written).then(|| Self::key(&b.hint));
        let key = Self::key(&b.hint);
        let keys = Self::keys(b);
        let keys = |(k, _): (&Arc<str>, _)| k.clone();
        let keys: Vec<Arc<str>> = (s.by_hint.sorted().map(keys))
        let later = self.later(held, listed);
        let levels: Vec<Arc<str>> = levels.iter().filter(free).cloned().collect();
        let log = !self.settled;
        let log = self.slots[lvl].log;
        let log = self.slots[lvl].log;
        let lv: Vec<Arc<str>> = vec![Arc::from("ℓ"), Arc::from("x4")];
        let lv: Vec<Arc<str>> = vec![Arc::from("ℓ"), Arc::from("x4")];
        let lvl = self.slots.len() - 1;
        let lvl = self.slots.len();
        let mark = self.taken.mark();
        let moving = if !was_written {
        let moving = self.namesakes_from(&key, from);
        let mut add = |n: &str, work: &mut Vec<Arc<str>>| {
        let mut b = b.clone();
        let mut b = b.clone();
        let mut best: Option<(u64, usize, bool)> = None;
        let mut binder = facts(&mut Lcg(1));
        let mut by: BTreeMap<Arc<str>, Vec<usize>> = BTreeMap::new();
        let mut cand = names.fresh(base.clone());
        let mut claim: Map<Arc<str>, (u64, usize)> = Map::default();
        let mut decided: Vec<String> = vec!["‹hidden›".to_string(); n];
        let mut display: Vec<Arc<str>> = (0..n).map(|l| s.slots[l].b.hint.clone()).collect();
        let mut ext: BTreeMap<Arc<str>, Vec<Arc<str>>> = BTreeMap::new();
        let mut first: Vec<usize> = (0..n).rev().filter(|&l| shown[l] && writable[l]).collect();
        let mut fixed = Names::default();
        let mut given = 0;
        let mut giving: Map<u64, u32> = Map::default();
        let mut hidden = Vec::new();
        let mut hints: Vec<Arc<str>> = Vec::new();
        let mut in_the_first_turn = order.len();
        let mut k = names.suffixes_of(&base).next().map_or(1, |(k, _)| k + 1);
        let mut k = stays + 1;
        let mut ks = vec![Self::key(&b.hint)];
        let mut labels = Names::default();
        let mut labels = Names::default();
        let mut levels: Vec<usize> = Vec::new();
        let mut levels: Vec<usize> = Vec::new();
        let mut names = self.taken.clone();
        let mut names: Vec<Arc<str>> = names.to_vec();
        let mut names: Vec<Arc<str>> = Vec::with_capacity(fixed.len());
        let mut order: Vec<usize> = (0..reqs.len()).collect();
        let mut order: Vec<usize> = Vec::with_capacity(levels.len());
        let mut out = vec![h.clone()];
        let mut out = Vec::with_capacity(b.written as usize + b.shadows.len());
        let mut out: Vec<Option<R>> = reqs.iter().map(|_| None).collect();
        let mut p = key;
        let mut pushed = 0;
        let mut reserved: Vec<Arc<str>> = Vec::new();
        let mut runs = self.bound_runs.borrow_mut();
        let mut s = LiveScope::new(&[], Box::new(global), Box::new(|_: &str| false));
        let mut s = LiveScope::new(&[], Box::new(global), Box::new(|_: &str| false));
        let mut s = LiveScope::new(&[], Box::new(|_: &str| false), Box::new(|_: &str| false));
        let mut s = LiveScope::new(&[], Box::new(|_: &str| false), Box::new(|n: &str| n == "f"));
        let mut s = LiveScope::new(&[], Box::new(|n: &str| n == "A"), Box::new(|_: &str| false));
        let mut s = LiveScope::new(&[], no(), no()).in_a_text_that_binds(Box::new(bound));
        let mut seeds = popped_keys;
        let mut seen: BTreeMap<Arc<str>, ()> = BTreeMap::new();
        let mut seen: Map<Arc<str>, ()> = Map::default();
        let mut sfx: BTreeMap<String, Vec<u64>> = BTreeMap::new();
        let mut shown_by: Map<usize, Arc<str>> = Map::default();
        let mut slots: Vec<(u64, usize, Arc<str>)> = Vec::new();
        let mut taken = Names::default();
        let mut taken = Names::default();
        let mut taken: BTreeMap<String, u32> = BTreeMap::new();
        let mut to = k + 1;
        let mut want: BTreeMap<Arc<str>, std::collections::BTreeSet<super::Claim>> =
        let mut work: Vec<Arc<str>> = Vec::new();
        let mut writable = vec![false; n];
        let n = s.depth();
        let n = s.depth();
        let n = s.depth();
        let no = || Box::new(|_: &str| false);
        let now = self.slot_log.len();
        let of_the_context: Vec<usize> = mentioned.iter().copied().filter(|&l| l < from).collect();
        let order: Vec<usize> = (0..n)
        let order: Vec<usize> = order.iter().map(|&l| floor + l).collect();
        let out = match prefix {
        let own = |n: &str| (self.own)(n) || self.held.iter().any(|it| **it == *n);
        let own_is = own.as_ref().map(|(k, _)| k.clone());
        let owned_before = self
        let p = antt_text::print::Printer::of(g, antt_terms::StackBudget::UNLIMITED)
        let p = self.taken.holder(key)?.checked_sub(self.floor)?;
        let popped_keys = Self::keys(&self.slots[lvl].b);
        let prefix = (depth < self.slots.len()).then(|| {
        let print = |scope: &Self, listed: &[bool]| {
        let printed = print(self, listed);
        let proper = if written {
        let quiet: Vec<Arc<str>> = (0..s.depth())
        let quiet: Vec<Arc<str>> = (0..s.depth())
        let runs = runs.entry(h.clone()).or_default();
        let sc = p.scope(&hints, &first, &[], &reserved, &[]);
        let shown: Vec<bool> = (0..n)
        let shown: Vec<bool> = (0..n)
        let shown_as: Arc<str> = self.taken[self.floor + lvl].clone();
        let slots = &self.slots;
        let Some(innermost) = (mentioned.iter().copied())
        let Some(names) = self.batch.take() else {
        let stays = (self.taken.suffixes_of(h))
        let taken = Names::of_levels(level_names);
        let terms: Vec<TmId> = reqs.iter().map(|&(_, t)| t).collect();
        let unnamed = |s: &Self, l: usize| l < s.slots.len() && !s.shown(l);
        let w = |h: &str| LiveBinder {
        let was_written = self.slots[lvl].b.written;
        let would = |l: &usize| {
        let written = !blank && rng.coin(4);
        let written = !blank && rng.coin(4);
        let written = Known {
        let written = order.len();
        let written: Vec<usize> = claims.map(|claim| claim.1.0).collect();
        let x: Arc<str> = Arc::from("x");
        level_names: &[Arc<str>],
        levels.dedup();
        levels.sort_unstable();
        levels: &[Arc<str>],
        levels: &[Arc<str>],
        levels: &[Arc<str>],
        levels: &[Arc<str>],
        levels: &[Arc<str>],
        listed: &[bool],
        listed: &mut [bool],
        LiveBinder {
        LiveBinder {
        LiveMark {
        LiveScope {
        LiveScope { bound, ..self }
        mentioned: &[usize],
        mentioned: &[usize],
        mentioned: &[usize],
        mentioned: &[usize],
        mut show: impl FnMut(&mut Names, usize, Beside<'_>, TmId) -> R,
        names.truncate(self.floor);
        names: &[Arc<str>],
        names: &Names,
        Names::base_of(hint.clone())
        oracle_print(levels, global, s, &[], &[])
        order.extend_from_within(written..);
        order.sort_by_key(|&i| reqs[i].0);
        out
        out
        out
        own: Box<dyn Fn(&str) -> bool + 'g>,
        own: Option<(Arc<str>, Vec<usize>)>,
        own: Option<(Arc<str>, Vec<usize>)>,
        p.collect_fixed_names_and_labels(t, &mut fixed, labels);
        p: &Copier<'_>,
        p: &Copier<'_>,
        p: &Copier<'_>,
        p: &Copier<'_>,
        p: &Copier<'_>,
        printed
        reqs: &[(usize, TmId)],
        reqs: &[(usize, TmId)],
        reqs: &[(usize, TmId)],
        reqs: &[(usize, TmId)],
        runs.insert(k, to);
        s.assign(0, &b("w", 11, &[("x", 7)]));
        s.assign(0, &b("x", 7, &[]));
        s.assign(0, &f(true, true));
        s.assign(1, &b("x", 7, &[]));
        s.assign(2, &b("x", 7, &[("x", 7)]));
        s.assign(3, &b("z", 9, &[("x", 7), ("x", 7)]));
        s.assign(3, &w("x1")); // level 3 renamed away: level 1 owns A again
        s.pop();
        s.pop();
        s.pop();
        s.pop();
        s.pop();
        s.push(&b("x")); // level 15: the old owner (12) becomes x13
        s.push(&b("x", false)); // a third, not written: x4 (x3 is a global)
        s.push(&b("x", true)); // shadows it: the outer one becomes x'' (x' is a global), not x'
        s.push(&b("x", true)); // writable: x
        s.push(&b("x1")); // level 13
        s.push(&b("x1")); // level 14: shadows it
        s.push(&b("x3", true)); // written like a global: told apart from it, and x3 reserved
        s.push(&f(false, false));
        s.push(&f(true, false));
        s.push(&w("A")); // level 1: apart from the global → A'
        s.push(&w("A")); // level 3 claims A: level 1 no longer writable
        s.push(&w("y"));
        s.push(&w("z"));
        s: &LiveScope<'_>,
        s: &LiveScope<'_>,
        s: &LiveScope<'_>,
        s: &LiveScope<'_>,
        s: &LiveScope<'_>,
        seeds: &[Arc<str>],
        self.after_print(p, t);
        self.assign_all(std::iter::once((lvl, b)));
        self.batch = Some(Vec::new());
        self.by_hint
        self.by_hint.get(h).is_some_and(|v| !v.is_empty()) || self.kept(h) || self.taken_outside(h)
        self.claims
        self.concerns_a_binder(name) && ((self.global)(name) || self.own_or_held(name))
        self.concerns_a_binder(name) && (self.own)(name) && self.plain_owned(name).is_some()
        self.enter(lvl);
        self.enter(lvl);
        self.faces_bear
        self.found_again.contains(it)
        self.held.truncate(m.held);
        self.kept(key) || self.taken_outside(key)
        self.leave(lvl);
        self.leave(lvl);
        self.listed.get(lvl) == Some(&true)
        self.lost.contains(&lvl)
        self.lost.truncate(m.lost);
        self.name_for(p, reqs, &of_the_context);
        self.name_for(p, reqs, mentioned);
        self.name_for(p, reqs, mentioned);
        self.name_late(mentioned, 0);
        self.name_late(mentioned, 0);
        self.name_late(mentioned, from);
        self.newest_claimant(key, below)
        self.owns_its_name(lvl) && !self.slots[lvl].b.applied_only
        self.reserve_fixed(p, t, &mut labels);
        self.reserve_labels(&labels);
        self.reserve_labels(&labels);
        self.reserved.pop();
        self.reserved.push(None);
        self.restore_slots(log);
        self.restore_slots(m.slots);
        self.settled = true;
        self.show_as_named(p, reqs, &[], show)
        self.show_as_named(p, reqs, &[], show)
        self.slot_log.push((lvl, self.slots[lvl].clone()));
        self.slots.get(lvl)?.b.record
        self.slots.get(lvl)?.b.telescope.clone()
        self.slots.len()
        self.slots.pop();
        self.slots.push(LiveSlot {
        self.slots[lvl] = LiveSlot { b, log };
        self.slots[lvl].b.clone()
        self.slots[lvl].b.instance
        self.slots[lvl].b.kind
        self.slots[lvl].b.part_of.as_deref()
        self.slots[lvl].b.record
        self.slots[lvl].b.record = Some(record);
        self.slots[lvl].b.telescope.clone()
        self.taken.count_of(name) > u32::from(self.taken.holder(name).is_some())
        self.taken.pop();
        self.taken.push(Self::placeholder());
        self.taken.reassign(&clear, &order, log, |names, i| {
        self.taken.rollback(m.taken);
        self.taken.rollback(mark);
        self.taken.seal_marks();
        self.touch(&names);
        self.touch(&names);
        self.touch_levels(&touched, &levels);
        self.touch_levels_with(names, &[], own);
        self.touch_levels_with(names, extra, None);
        self.touch_with(&keys, Some((key.clone(), moving)));
        self.touch_with(&seeds, Some((hint.clone(), moving)));
        self.touch_with(names, None);
        self.truncate(m.depth);
        self.under_a_face.contains(&t)
        self.writable.get(lvl) != Some(&true) || self.slots[lvl].b.applied_only
        self.writable.get(lvl).copied().unwrap_or(false)
        self.writable.pop();
        self.writable.push(false);
        Self::fresh_in(&self.taken, &kept, &b.hint)
        Self::written_by_in(&self.slots, &self.writable, lvl, name)
        show: impl FnMut(&mut Names, usize, Beside<'_>, TmId) -> R,
        show: impl FnMut(&mut Names, usize, Beside<'_>, TmId) -> R,
        show: impl FnOnce(&mut Names, usize, Beside<'_>) -> R,
        slots.sort_by_key(|x| std::cmp::Reverse(x.0));
        t: TmId,
        taken.push("x9223372036854775807".into());
        taken.push("x9223372036854775808".into());
        to
        use antt_text::copy::TypeHead;
        what: &str,
        what: &str,
        while !levels.is_empty() {
        while given < held.len() + 1 {
        while is_bound(to) {
        while kept(&cand) {
        while let Some(h) = work.pop() {
        while let Some(q) = p.strip_suffix(|c: char| c == '\'' || c.is_ascii_digit()) {
        while self.slot_log.len() > len {
        while self.slots.len() > depth {
        writable.get(lvl) == Some(&true)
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
        } else {
        } else {
        } else {
        })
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
    #[cfg(test)]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    ) -> (Vec<String>, Vec<bool>, Vec<bool>) {
    ) -> (Vec<String>, Vec<bool>, Vec<bool>) {
    ) -> (Vec<String>, Vec<bool>, Vec<bool>) {
    ) -> (Vec<usize>, Map<Arc<str>, ()>) {
    ) -> Arc<str> {
    ) -> LiveScope<'g> {
    ) -> R {
    ) -> Vec<R> {
    ) -> Vec<R> {
    ) -> Vec<R> {
    ) -> Vec<String> {
    ) {
    ) {
    ) {
    // arbitrary global sets and suffixed spellings can be checked.
    // by LiveScope::fresh_in, shown binders named like a global reserving that name — so
    // The STATED rule as oracle: Printer::scope's order, names
    //! against the whole-scope rule `Printer::scope` applied to the same facts — the rule it must
    //! antt-text, `print.rs`.)
    //! equal by construction. (`Names`' own undo discipline is held to a scanning oracle in
    //! Randomized checks: `LiveScope` (incremental, closure-based)
    /// ([`LiveScope::print_prefixes`]). Empty where there is no such record
    /// ([`Self::candidates`]) to the live spellings those names ARE or have as a prefix (`x`
    /// ([`Self::hidden_by_a_written_binder`]): the binder that holds one may lie past `depth`, where the table does
    /// ([`Self::reserve_labels`]).
    /// (`(depth, term)`; `mentioned`: the unnamed binders any of them mentions), by ONE
    /// (a level parameter, a reservation — quiet, or a print's fixed name): by count, so a name
    /// (a shown binder named like a global keeps that name, and so its suffixed readings, from
    /// (level, its slot before) for every change of a level's facts, oldest first
    /// (nothing to do otherwise — the rollback undid it all).
    /// [`LiveBinder::instance`] of the binder at `lvl`.
    /// [`LiveBinder::kind`] of the binder at `lvl`.
    /// [`LiveBinder::part_of`] of the binder at `lvl`.
    /// [`LiveBinder::record`] of the binder at `lvl`.
    /// [`LiveBinder::telescope`] of the binder at `lvl`.
    /// [`LiveScope::newest_claimant`] reads
    /// [`LiveScope::prefixes`] hands out every base that [`Names::readings`] reads a name into, and the base of every name that [`Names::suffixed`] makes.
    /// [`Self::assign`] of several levels, with one decision for all.
    /// [`Self::newest_claimant`] computed by scanning every binder of the family; the tests hold
    /// [`Self::print_prefixes`] with `show` in the printer's place ([`Self::show_at`]), for terms that stand in no record.
    /// [`Self::print_prefixes`]'s. O(the context's depth times `held`).
    /// [`Self::restore`] alone: do not pop below the depth at which it was held. For a telescope's binders, none of which has a second name ([`LiveBinder::shadows`]).
    /// [`Self::show_prefixes`] for a scope whose binders from the level `from` on are no part of the context: they were pushed for the terms, which stand beneath them. Like a
    /// [`Self::writable`], and `name` is a name that it was written by. A writable binder whose written name is kept from it (a
    /// [`Self::written_by`], of the fields that it reads: a print holds `taken` meanwhile.
    /// `antt_text::copy::Variables::faces_bear_on_instances`
    /// `antt_text::copy::Variables::is_found_again`
    /// `antt_text::copy::Variables::stands_under_a_face`
    /// `Cx::writable` on the scope's facts: surface slots newest first (by age), each spelling
    /// `fresh` hands out past the highest suffix that stays in use — one per mover and one to
    /// `hint` is the binder's own written name (the reader can write it by that name unless an
    /// `push`) unless the closure reaches that hint again from another spelling.
    /// `reqs` shown by the names that [`Self::name_for`] settled.
    /// `slot_log.len()` when this level was pushed: popping it undoes later changes
    /// A binder that can never take a name (not written, not proper: an anonymous `_`) stays
    /// A binder that is written only applied holds an own name as a written binder does, until a nearer binder is written by it. It never counts as writable.
    /// a binder the print's fixed names displaced where they put it: re-decide those families
    /// A copy of the name table holding the first `depth` binders' CURRENT names (plain pushes,
    /// a global's exact name — it takes the next suffix — and a shown binder named like a global
    /// A settled scope does not log its re-decisions, so the rollback that ends a print leaves
    /// A spelling something is decided on: a binder is hinted so, or it is a global's or a
    /// after [`LiveScope::end_batch`]: names are no longer logged for undo (a scope built in one
    /// After a print's reservations of `names` were rolled back: in a settled scope (whose
    /// again from elsewhere, when all of them are.
    /// against the scan it replaces, for every indexed spelling and every bound.
    /// An empty context under a definition with these level parameter names; `global` says
    /// As [`Self::touch`], but for the hint in `own` re-decide only the given levels of it (a
    /// As [`Self::touch`], with `extra` levels re-decided too (a binder whose facts changed so
    /// assignment of names — the fixed names of all of them kept from the binders, the mentioned
    /// away, it was hidden): whoever that affects — under the old hint and the new — is
    /// batch is never restored; pops re-decide what they affect)
    /// before and after a change, its namesakes outside it stand (the rule decides it first and
    /// binder inside a term, and unlike one of the context, such a binder gives way to a label of a record type that a term shows.
    /// binder of the context gives way to one (`Copier::collect_fixed_names_and_labels`). The caller reserves them once the context is named
    /// binder: its own name before a name it shadows. (No scope the elaborator builds has two
    /// binders hold now (`held`, given up first): the plain `h`, and the run of suffixed names
    /// binders pushed, facts changed, names recomputed.
    /// binders, the unnamed binders it mentions (`mentioned`: levels, outermost first) and those outside them named after
    /// both displayed by a binder and reserved still reads as taken outside.
    /// brings: whole, or behind a qualifier).
    /// but the one that is writable by it. (Also asked where the question is only what a change may affect: for that
    /// by level: what is printed is part of a record that has a line for the binder, with its name and its type
    /// by name, the runs `[from, to)` of suffixes under which it was found bound ([`LiveScope::past_the_bound`])
    /// caller, but which binder is WRITABLE is derived state, so the hints involved are
    /// character at a time (`x'3` ↦ `x'`, `x`). It hands out more than [`Names::readings`] reads (`x10` ↦ `x1`), which costs a re-decision and no more.
    /// claim is the binder's own current name, not one it merely shadows (then nobody below
    /// claim of that spelling among them (as the surface scope resolves it) — and only if that
    /// claims of one age; facts assigned by hand do.)
    /// cleared and re-decided together by the rule, so no order between families is assumed.
    /// closure follows the names its binders display now and could take next
    /// component a sibling clause's pattern named, re-named by this clause's alias): not
    /// context and the terms together, except that each item named in a text over fewer than all the binders is held against the later binders' names ([`Later`]). The assignment STAYS (so [`Self::name`] agrees with
    /// context gives them (a message about an outer binder's type shown under the goal's
    /// context: its `x'` is the context line's `x'`): the fixed names it mentions kept from the
    /// could call two such binders by one name. (The name still hangs on the fixed names that the print
    /// counts as suffix 3 of `x'`), and the hint's own live prefixes. Everything reached is
    /// Decide the names of these binders by the rule: all given up, then the writable ones
    /// displayed, but each still claims its spelling against earlier slots, as every surface slot
    /// displays an own item's name only if it is writable by that name. One that is writable by an own item's name
    /// displays exactly that, unless the name is a global's too. It holds between prints and
    /// does
    /// during one.
    /// every binder but the one that is WRITABLE by it: that binder really hides the item in the source, keeps its
    /// every other binder: the rule's reserved names)
    /// everything else ([`Self::name_late`]), both for this showing only. `show` is given the names taken, the
    /// exactly what it was, names and derived flags, step after step (also where a print
    /// facts; or the name was reserved): re-decide every binder that can be affected.
    /// For a text over the first `depth` binders.
    /// for each name `p` that a live hint may read as with a suffix taken off ([`Self::prefixes`]): those
    /// for it. `listed`, by level: the record has a line for the binder, with its name and its type. Such a name says which variable
    /// For the pushed or popped binder's own hint, `own` restricts which namesakes move (see
    /// fresh for it, and that who is said to hold a name does.
    /// global reserving that name first).
    /// global's, the library's) is displayed with a suffix, which is the display's own.
    /// hints (`x` ↦ `x1`, `x13`, `x'`, `x'3`, `x30`, …) — the spellings that read as `p` plus a
    /// How many binders it names.
    /// inner binder is written the same, or the surface numbering in force leaves it out)
    /// innermost first, then the other shown ones outermost first, in two turns — only names that change are
    /// it has a name of its own worth listing even when not writable (a declared name that is
    /// it is a `let` that is defined as this part of an earlier variable (`antt_text::copy::Variables::let_of`)
    /// it is then displayed by (that name, else its current hint).
    /// it is, and of what type, to whoever reads the record, though the reader cannot write it. Not where a
    /// it shadows.
    /// it: a global, a level parameter, a reservation (then even the claimant is suffixed, and
    /// its display hint (the written name if writable, else a written or declared name)
    /// its type was a metavariable when the binder was made: `record` may be told once that is solved; no name hangs on it
    /// Keep `labels` from the binders of the terms that are printed next, and from them alone: nobody is re-decided. Undone by rolling `taken` back.
    /// Keep the fixed names `t` mentions from every binder for this print, but an own name ([`Self::own`]) from the binder
    /// keeps from the binders.) It costs a walk over those levels; a term that mentions no unnamed binder costs nothing. `from`: the levels below it, the outer binders, have been
    /// keeps that name from the others.
    /// later slots claim a spelling before earlier ones, whatever levels they name); 0 unwritten
    /// left out of display (a match has superseded it)
    /// level parameter's name.
    /// level parameters and the globals shown binders are named like), `late` unshown binders
    /// mentions (`mentioned`), after everything else, outermost first: also those that the term does not mention. So the name that
    /// move: the rule names the non-writable ones outermost first, so those outside stand).
    /// name or one it shadows (the one the surface scope resolves the spelling to).
    /// Name, for the duration of one print, every unnamed binder from the context's outermost up to the innermost one that the term
    /// named after everything else. An own item's name (`s.own`) is kept from every binder but the one that is
    /// named by an earlier call, and keep what they got.
    /// names during the print must be the rule's with those reservations, and the scope after it
    /// names itself only in a call. It holds its name as any written binder does. Where a variable would stand alone, as among a metavariable's arguments, it counts as
    /// names that a print spells, `lib.M.f'`, are taken by no binder, so asking would only tie the declaration's record and its module's checked file to another module.
    /// New facts for level `lvl` (a name for it arrived later, an inner binder took its name
    /// no position): how often each spelling is taken, which suffixes of it are in use, what is
    /// not `_`, and not a definition only the compiler can name)
    /// not show it, and the text is still for a reader of the whole context ([`Later`]).
    /// nothing listed, if that can make a difference: if a listed binder is one that the reader does not write by its name.
    /// nothing to undo) and the fixed names of `terms` reserved above them: what printing a term
    /// O(the context's depth) when `depth` is below [`Self::depth`], and each item that `t` names is held against the later binders' names ([`Later`]); in place
    /// of an instance variable: `antt_text::copy::Variables::is_an_instance`
    /// of such a function: the positions of its signature, if one of them is implicit (`antt_text::copy::Variables::telescope`); no name hangs on it
    /// one age, the outermost binder's, its own name before one it shadows: what
    /// one binder the answer is too wide there, which costs a re-decision and no more.)
    /// one that cannot be written ([`LiveScope::writable`]).
    /// or one that an `open` line brought and that is in force, or a part of the name of an operator in scope, or a word that would be read as a section of one that is an item: an own name. Such a name is kept from
    /// other names the binder was WRITTEN by before its current one, with their ages (a
    /// otherwise.
    /// out of the indexes — it is named only when a print mentions it, after everything.
    /// per level: the global's name it is displayed by and holds reserved on its account, if any
    /// per level: whether the last recompute made it the WRITABLE holder of its hint
    /// position from which they are `t`'s variables', and [`Beside`].
    /// Print several terms, each over the first `depth` binders of this context
    /// push or pop knows which of its namesakes can move) — unless the closure reaches that hint
    /// re-decided.
    /// re-decisions are not logged) re-decide whom they affected; elsewhere the rollback did it.
    /// reads as base "x1" + 3 — a shadowed "x1" decided after it must become "x14".
    /// recomputed (idempotent on the names).
    /// Release back to `depth` binders.
    /// Release the innermost binder, undoing every change made since it was pushed.
    /// Replay many steps, settling names once at [`Self::end_batch`] (a scope built from
    /// reserves a binder's plain name).
    /// scope that was built for a goal's record also a whole type ([`LiveScope::tell_the_record`]) (`antt_text::copy::Variables::record`); no name hangs on it
    /// scope that was built for one goal's record, which holds more of a binder's type than its facts do.
    /// scope's floor — popping a binder afterward undoes nothing of it, and re-decides only what
    /// scoped at a shallower point of this context needs. With it, those of the fixed names that are not reserved
    /// scratch for one goal record or message: linear in the context however names repeat).
    /// Sets [`LiveBinder::record`] of the binder at `lvl`, of whose type at most the head was known, for the prints that this scope makes from now on. No name hangs on it. For a
    /// Settle everything touched since [`Self::begin_batch`], once; what was settled is then the
    /// shadowed thirteen deep takes `x13`, which is suffix 3 of a live `x1`; `x'3` written
    /// shadows), ordered so that the set's LAST element is the newest claim and, among claims of
    /// Show `t`, a term over the first `depth` binders of this context, by the names the WHOLE
    /// Some of [`HINTS2`], as the names that the text binds.
    /// Something about these names changed (a binder so hinted arrived, left, or changed its
    /// sort that the term prints is primed away from it). Undone by rolling `taken` back. The LABELS of record types in `t` are added to `labels` and not reserved: no
    /// spare, kept and bound names ([`Self::kept`], [`Self::bound`]) skipped as [`Self::fresh_in`] skips them. (From the suffix 2⁶³ on `fresh` may give a longer name, which begins with one of these.)
    /// such a binder gets hangs on the context, and not on which of them the term mentions. Otherwise two terms of one message, printed apart,
    /// suffix in use — and never a name that `kept` says is kept from the binder (told apart from it by the next
    /// suffix).
    /// suffix, so that their names move `p`'s suffix count
    /// Swaps [`LiveBinder::record`] of each binder that `records` lists, by its level, with what it lists.
    /// taken and on the taken names that read as its hint plus a suffix; so from each hint the
    /// text of the record is cut short, or is so long that `antt check` cuts it: the part that tells may be what was cut. Then `listed` is cleared, and all is printed again by the same names with
    /// that affects), names the mentioned unnamed binders late, and rolls the table back — the
    /// that binder's leaving affects.
    /// that is writable by it: reserve them and re-decide whoever that affects (a binder named like a definition or a
    /// that it left the indexes still has a name to give up).
    /// The binder below `below` whose written name would claim `key`: the NEWEST
    /// The binder holding the NEWEST claim of `key` below `below`, by its current
    /// The binder that displays exactly `key` and is writable by it, if any: while one does,
    /// The binder's current facts.
    /// The binders hinted `key` at levels `from` and inward (the ones a change at `from` can
    /// The binders that have `name` as a hint which is not written, and do not give way.
    /// The claims binder `lvl` makes as its facts stand: its own name if written, and every name
    /// The claims index against the slots it is kept from, and [`LiveScope::newest_claimant`]
    /// The claims index breaks ties as the scan does — equal ages: the outermost binder; in one
    /// The closure follows a recomputed binder's CURRENT name into the bases it reads as, but not
    /// The closure of hints whose binders' names can interact with a change to `seeds`, and
    /// the declared record or the definition at the head of its type, if the context's entry itself shows that, or the solution of the metavariable that the entry is; in a
    /// The display name of the binder at level `lvl` (`‹hidden›` if it has none).
    /// The first suffix from `k` on under which the text does not bind `h`. A run of bound ones is walked once: under `y0 … y3999` a thousand binders ask about `y1`.
    /// the hints more than one binder carries (where shadowing can matter)
    /// The hover path: between steps a PRINT reserves the term's fixed names (re-deciding whom
    /// the index to it.
    /// The innermost binder.
    /// the levels hinted by each exact name, ascending
    /// the levels of such binders, outermost first, leaving out any whose name the end of `hidden` holds already
    /// the levels that lost their written names to one of them
    /// the lines; [`Self::restore`] takes it back): for a record printed once from a scope built
    /// the live CLAIMS of each exact name (a written binder's own name, and each name a binder
    /// the name it is ABOUT to take: fourteen binders hinted x make the old owner "x13", which
    /// the name that it was declared by would mean something else when pasted, as a rule a signature's argument; counts only where `hint` is not written
    /// The names a recompute of `h`'s binders could newly take, given the names its moving
    /// The names that `key` may read as with a suffix taken off: what is left by stripping a trailing run of digits and primes, one
    /// the names that the text binds here with no level ([`LiveScope::hold`]), each once, oldest first
    /// the next surface-slot sequence number ([`LiveBinder::age`])
    /// The one assignment of names by which `reqs` are shown.
    /// The one place the live rule departs from `Printer::scope`: a binder is never displayed by
    /// the order of its namesakes matters from the outermost).
    /// the others outermost first, each past the names already taken).
    /// The reader writes it by `hint`, but only applied: it is a function being defined, in a reading of its clause in which the function is a variable, and a function
    /// The rule's name for `hint` against `names`: the hint if free, else one past the highest
    /// The spellings a binder is indexed under: its hint's key, and the names it shadows.
    /// The STATED rule (Printer::scope's order, names by fresh_in, shown binders named like a
    /// The STATED rule, mid-print too: `fixed` names reserved before any binder (after the
    /// The text binds `name` here with no level. Earlier binders can no longer be written by it, and prints treat it as taken ([`Beside`]). Undone by
    /// The whole-scope rule on the current facts: `Printer::scope` fed all of them at once.
    /// their names, in that order; then [`LiveScope::prefix_table`]'s second result, which counts at every depth
    /// this scope has that very hint (`mlib.M.c`, an eliminator's method for the constructor `lib.M.c`; `f.@generated`, a host's generated function, while its clauses are read). The dotted
    /// those binders' levels, ascending. A binder's name depends only on whether its hint is
    /// to its newest slot, a level writable by the newest of its names that won — and the name
    /// touched, recomputed ONCE at the end rather than per step
    /// Under `y0 … y1999` each binder asks for the names that `y1`, `y12` and the like could take next, past those that the text binds.
    /// Undo everything since `m` (taken while the scope was no deeper than it has been since):
    /// Undo fact changes back to `len` of the log; the names are already rolled back by the
    /// unnamed binders and those outside them named last ([`Self::name_late`]). One name table is rebuilt outermost first, so the time is linear in the
    /// What `n` answers about the names taken, held to a scan of them (`reserved`: those taken with
    /// What is hidden in the texts that are shown over shallower parts of this context. `held`: [`Self::prefix_table`]'s second result. `listed`: as
    /// What the rule on own items' names is for, said of the names themselves and not by way of the oracle. A binder
    /// when its written name was given (a surface slot's sequence number, assigned by the scope:
    /// Whether [`Self::hold`] took its written name from the binder at `lvl`.
    /// Whether `name` is a global's, which is kept from every binder, or an own name ([`Self::own`]), which is kept from every binder
    /// Whether `name` is an own name ([`Self::own`]) and a binder of this scope is writable by it: the binder keeps the name, and
    /// Whether `name` is taken by something that is not a binder of this scope displaying it
    /// Whether `name` is the very name that the reader writes the binder at `lvl` by (`antt_text::copy::Written`): the binder is
    /// whether a name is a global's (a binder never displays one: it takes the next suffix)
    /// whether a name is a global's (no binder displays one).
    /// whether a name is how an item of the module being checked is written inside it, or is one that a `use` line of its header brings,
    /// Whether the binder at `lvl` currently has a name (writable here, or proper; not hidden).
    /// Whether the binder at `lvl` is the one the reader writes by its name here, and can write alone ([`LiveBinder::applied_only`]).
    /// Whether the binder at `lvl` is the one the reader writes by its name here.
    /// whether the declaration's text binds a name somewhere, or writes it as a pattern's label. The binder may be in the context under another name, as one of the signature's that the clause renames.
    /// Whether the display need ask [`Self::global`] and [`Self::own`] about `name`. A bare name: always; no other module's edit can move the answer. A dotted name: only if a binder of
    /// Whether the plain spelling `key` is kept from this family's claimant by something outside
    /// while a whole lineage is replayed at once ([`LiveScope::begin_batch`]): the hints
    /// whoever prints the item for a reader at this scope's depth writes it whole (an opened field: as a projection; what the header
    /// With [`Self::bound`].
    /// would be writable by `key`). Whether it is then writable also needs it not hidden.
    /// writable by it.
    /// written name, and the item is told apart instead (an opened field is then written as a projection)
    /// written to the undo log ([`Names::reassign`]).
    ];
    ];
    ];
    b: LiveBinder,
    batch: Option<Vec<Arc<str>>>,
    bound: Box<dyn Fn(&str) -> bool + 'g>,
    bound_runs: std::cell::RefCell<Map<Arc<str>, std::collections::BTreeMap<u64, u64>>>,
    by_hint: Map<Arc<str>, Vec<usize>>,
    claims: Map<Arc<str>, std::collections::BTreeSet<Claim>>,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::manual_range_patterns,
    clippy::needless_range_loop,
    clippy::type_complexity
    const GLOBALS2: &[&str] = &[
    const HINTS2: &[&str] = &[
    const HINTS: &[&str] = &[
    const OWN2: &[&str] = &["x", "y", "n'", "x1", "f", "x4", "y'", "xs", "a_b", "a_b''"];
    contested: Map<Arc<str>, ()>,
    depth: usize,
    extensions: Map<Arc<str>, Vec<Arc<str>>>,
    faces_bear: bool,
    floor: usize,
    fn a_binder_never_takes_a_globals_name() {
    fn a_binder_that_is_written_only_applied_holds_its_name() {
    fn a_kept_name_gives_way_to_no_name_that_is_taken() {
    fn a_new_name_reading_into_another_base_is_followed() {
    fn a_reassigned_claimant_frees_the_outer_binder() {
    fn a_run_of_names_that_the_text_binds_is_walked_once() {
    fn affected(
    fn after_print(&mut self, p: &Copier<'_>, t: TmId) {
    fn after_rollback(&mut self, names: &[Arc<str>]) {
    fn bound2(mask: u64) -> Box<dyn Fn(&str) -> bool> {
    fn candidates(&self, h: &Arc<str>, held: &[Arc<str>]) -> Vec<Arc<str>> {
    fn cannot_be_written(&self, lvl: usize) -> bool {
    fn check_claims(s: &LiveScope<'_>, what: &str) {
    fn check_names(n: &Names, reserved: &[Arc<str>], what: &str) {
    fn check_own_names(
    fn check_scope(g: &antt_terms::Globals, levels: &[Arc<str>], s: &LiveScope<'_>, what: &str) {
    fn check_scope2(
    fn claims_of(&self, lvl: usize) -> Vec<(Arc<str>, Claim)> {
    fn concerns_a_binder(&self, name: &str) -> bool {
    fn enter(&mut self, lvl: usize) {
    fn every_base_that_a_name_reads_into_is_handed_out() {
    fn faces_bear_on_instances(&self) -> bool {
    fn facts(rng: &mut Lcg) -> LiveBinder {
    fn facts2(rng: &mut Lcg, hints: &[&str]) -> LiveBinder {
    fn fresh_for(&self, b: &LiveBinder) -> Arc<str> {
    fn gives_way(&self, lvl: usize) -> bool {
    fn hidden_by_a_written_binder(&self, name: &Arc<str>) -> bool {
    fn indexed(b: &LiveBinder) -> bool {
    fn is_an_instance(&self, lvl: usize) -> bool {
    fn is_found_again(&self, it: &antt_text::copy::Found) -> bool {
    fn kept(&self, name: &str) -> bool {
    fn key(hint: &Arc<str>) -> Arc<str> {
    fn keys(b: &LiveBinder) -> Vec<Arc<str>> {
    fn later(&self, held: Vec<Arc<str>>, listed: &[bool]) -> Later {
    fn leave(&mut self, lvl: usize) {
    fn leave_key(&mut self, lvl: usize, key: Arc<str>) {
    fn let_of(&self, part: &antt_text::copy::PartOf) -> Option<usize> {
    fn live(&self, h: &str) -> bool {
    fn live_scope_agrees_with_the_old_rule_random() {
    fn live_scope_agrees_with_the_stated_rule_random() {
    fn name_for(&mut self, p: &Copier<'_>, reqs: &[(usize, TmId)], mentioned: &[usize]) {
    fn name_late(&mut self, mentioned: &[usize], from: usize) {
    fn names_of(n: &Names) -> Vec<Arc<str>> {
    fn namesakes_from(&self, key: &Arc<str>, from: usize) -> Vec<usize> {
    fn newest_claimant(&self, key: &Arc<str>, below: usize) -> Option<(usize, bool)> {
    fn newest_claimant_by_scan(&self, key: &Arc<str>, below: usize) -> Option<(usize, bool)> {
    fn oracle(
    fn oracle2(
    fn oracle_print(
    fn own_or_held(&self, name: &str) -> bool {
    fn owner_candidate(&self, key: &Arc<str>, below: usize) -> Option<usize> {
    fn owns_its_name(&self, lvl: usize) -> bool {
    fn past_the_bound(&self, h: &Arc<str>, k: u64) -> u64 {
    fn placeholder() -> Arc<str> {
    fn plain_kept(&self, key: &Arc<str>) -> bool {
    fn plain_owned(&self, key: &Arc<str>) -> Option<usize> {
    fn prefix_table(&self, p: &Copier<'_>, depth: usize, terms: &[TmId]) -> (Names, Vec<Arc<str>>) {
    fn prefixes(key: &str, f: &mut dyn FnMut(&str)) {
    fn print_interleaved_random() {
    fn recompute(&mut self, levels: &[usize]) -> Vec<Arc<str>> {
    fn record(&self, lvl: usize) -> Option<antt_text::copy::TypeHead> {
    fn reserve_fixed(&mut self, p: &Copier<'_>, t: TmId, labels: &mut Names) {
    fn reserve_labels(&mut self, labels: &Names) {
    fn restore_slots(&mut self, len: usize) {
    fn show_as_named<R>(
    fn snapshot(s: &LiveScope<'_>) -> (Vec<Arc<str>>, Vec<String>) {
    fn stands_under_a_face(&self, t: TmId) -> bool {
    fn surface_resolution(s: &LiveScope<'_>) -> (Vec<bool>, Vec<Arc<str>>) {
    fn taken_outside(&self, name: &str) -> bool {
    fn takes_facts(&mut self, lvl: usize, b: &LiveBinder) {
    fn telescope(&self, lvl: usize) -> Option<Arc<[antt_text::copy::Position]>> {
    fn than(&self, depth: usize) -> &[Arc<str>] {
    fn the_claims_index_breaks_ties_as_the_scan_does() {
    fn touch(&mut self, names: &[Arc<str>]) {
    fn touch_levels(&mut self, names: &[Arc<str>], extra: &[usize]) {
    fn touch_levels_with(
    fn touch_with(&mut self, names: &[Arc<str>], own: Option<(Arc<str>, Vec<usize>)>) {
    fn written(&self, lvl: usize, name: &str) -> bool {
    fn written_by_in(slots: &[LiveSlot], writable: &[bool], lvl: usize, name: &str) -> bool {
    found_again: &'a [antt_text::copy::Found],
    global: Box<dyn Fn(&str) -> bool + 'g>,
    held: usize,
    held: Vec<Arc<str>>,
    hidden: Vec<Arc<str>>,
    impl Lcg {
    levels: Vec<usize>,
    listed: &'a [bool],
    log: usize,
    lost: usize,
    lost: Vec<usize>,
    next_age: u64,
    own: Box<dyn Fn(&str) -> bool + 'g>,
    pub age: u64,
    pub applied_only: bool,
    pub faces_bear: bool,
    pub fn assign(&mut self, lvl: usize, b: &LiveBinder) {
    pub fn assign_all<'b>(&mut self, all: impl Iterator<Item = (usize, &'b LiveBinder)>) {
    pub fn begin_batch(&mut self) {
    pub fn checkpoint(&self) -> LiveMark {
    pub fn depth(&self) -> usize {
    pub fn end_batch(&mut self) {
    pub fn facts(&self, lvl: usize) -> LiveBinder {
    pub fn hold(&mut self, name: Arc<str>) {
    pub fn in_a_text_that_binds(self, bound: Box<dyn Fn(&str) -> bool + 'g>) -> LiveScope<'g> {
    pub fn instance(&self, lvl: usize) -> Option<bool> {
    pub fn kind_of(&self, lvl: usize) -> crate::elab::LevelKind {
    pub fn lost_its_name(&self, lvl: usize) -> bool {
    pub fn name(&self, lvl: usize) -> &str {
    pub fn new(
    pub fn part_of(&self, lvl: usize) -> Option<&antt_text::copy::PartOf> {
    pub fn pop(&mut self) {
    pub fn print_prefixes(
    pub fn push(&mut self, b: &LiveBinder) {
    pub fn record(&self, lvl: usize) -> Option<antt_text::copy::TypeHead> {
    pub fn restore(&mut self, m: LiveMark) {
    pub fn show_at<R>(
    pub fn show_prefixes<R>(
    pub fn show_prefixes_beneath<R>(
    pub fn shown(&self, lvl: usize) -> bool {
    pub fn swap_records(&mut self, records: &mut [(usize, Option<antt_text::copy::TypeHead>)]) {
    pub fn telescope_of(&self, lvl: usize) -> Option<Arc<[antt_text::copy::Position]>> {
    pub fn tell_the_record(&mut self, lvl: usize, record: antt_text::copy::TypeHead) {
    pub fn truncate(&mut self, depth: usize) {
    pub fn would_take(&self, name: &Arc<str>) -> Vec<usize> {
    pub fn writable(&self, lvl: usize) -> bool {
    pub fn written_by(&self, lvl: usize, name: &str) -> bool {
    pub found_again: Arc<[antt_text::copy::Found]>,
    pub gives_way: bool,
    pub hidden: bool,
    pub hint: Arc<str>,
    pub instance: Option<bool>,
    pub kind: crate::elab::LevelKind,
    pub part_of: Option<Arc<antt_text::copy::PartOf>>,
    pub proper: bool,
    pub record: Option<antt_text::copy::TypeHead>,
    pub shadows: Vec<(Arc<str>, u64)>,
    pub telescope: Option<Arc<[antt_text::copy::Position]>>,
    pub under_a_face: Vec<TmId>,
    pub waits: bool,
    pub written: bool,
    pub(crate) fn fresh_in(
    reserved: Vec<Option<Arc<str>>>,
    settled: bool,
    slot_log: Vec<(usize, LiveSlot)>,
    slots: &'a [LiveSlot],
    slots: usize,
    slots: Vec<LiveSlot>,
    struct Lcg(u64);
    taken: Names,
    taken: usize,
    under_a_face: &'a [TmId],
    use antt_terms::syntax::Name;
    use std::collections::BTreeMap;
    use super::*;
    writable: &'a [bool],
    writable: Vec<bool>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[allow(
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Debug)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Display names for a context kept live, binder by binder: [`LiveScope`], over the kernel
//! printer's table of taken names ([`Names`]). Its one user is `elab::LiveNames`.
///
///
///   [`LiveBinder::shadows`]), and a binder is writable by the newest of its names that won;
///   `open` line brought, except for a binder that the source itself writes with that name ([`LiveScope::own`]);
///   binder for that print.
///   binder was written by claims its spelling, the newest claim wins ([`LiveBinder::age`],
///   each hint made fresh against everything decided before it (`x'`, `x''`, `x3`, … one past the highest suffix in use);
///   everything else, for that print only, and with it every binder not shown that lies outside it,
///   from the context's outermost on, so that its name does not hang on which of them the term mentions;
///   it would print `‹hidden›` — until a printed term mentions it: then it is named, after
///   like the rest — where who can be written by what follows the surface scope: every name a
///   suffix — and a shown binder NAMED like a global keeps that name reserved from the others;
///   written, unless the name is kept from it (a global's; a level parameter's is not, since levels are read apart), then suffixed
/// (their names count toward `h`'s suffixes and are decided in order with them) — followed to a
/// * (a fourth) a binder whose hint is not written, and is claimed for something else, takes a suffix ([`LiveBinder::gives_way`]);
/// * (a second addition) nor by a name that an item of the module being checked has inside it, or that a `use` line of its header or an
/// * (a third) no name that the display makes is one that the declaration's text binds or uses as a label ([`LiveScope::bound`]);
/// * (the addition) no binder is displayed by the exact name of a global — it takes the next
/// * a binder not shown (hidden, or neither written nor proper) takes no name — a reference to
/// * the binders the reader can WRITE take their hints first, innermost first: each exactly as
/// * the fixed names a printed term mentions (definitions, sorts, fields) are kept from every
/// * the other shown binders follow outermost first: first those whose hint is free, so that no suffix takes another binder's name, then the rest,
/// [`antt_text::print::Printer::scope`] applies to a whole scope at once, with one addition:
/// A point of a [`LiveScope`] to return to ([`LiveScope::restore`]).
/// a suffix. So a change to the binders hinted `h` touches: their namesakes; `h`'s live
/// across the step (the rule decides that one first and the rest outermost first past it), and
/// anything a name that moved newly reads into. A push or pop re-decides of its own namesakes
/// closure, cleared, and re-decided together in the rule's order — and again, to a fixpoint, for
/// come to stand behind, the word `Path`. One list serves texts of every depth.
/// deep context costs the term, not the context (hover information is one print per syntax node:
/// depends on two things: whether its hint is taken, and which taken names read as its hint plus
/// Display names for a context kept LIVE, binder by binder, so that printing a term under a
/// Every change is undoable to a [`LiveScope::checkpoint`]; popping a binder undoes what was
/// function of the binders' current facts, not of the order they arrived in — the rule
/// hides a name, a held one for instance; whether a name is the one that the reader writes a variable by ([`LiveScope::written_by`]); and which declared
/// hold it to [`antt_text::print::Printer::scope`] on the same facts.
/// is hidden, or other spellings join the closure.
/// Kept live by re-deciding, on each change, only the binders it can AFFECT. A binder's name
/// leaves and the plain name is kept from it (a global's), its claimant
/// live `x1`); and, when some of them take suffixed names, every live spelling extending `h`
/// meanwhile.
/// namesakes). Cost
/// One claim of a spelling ([`LiveScope::claims`]): its age (the surface slot's sequence number);
/// only the binder itself when it is not written (the rule decides it after all its
/// only those from the name's writable owner inward while a writable binder owns the plain name
/// per step: one binder for distinct names, and still one or two for a name repeated while a
/// prefixes (`x'3` counts toward `x'`); the live spellings that the names they hold, or could
/// re-decided since it was pushed; a scope built in one batch ([`LiveScope::begin_batch`]) is
/// record a variable is of ([`LiveBinder::record`]).
/// says which variable it is ([`Known`]'s `written`) hides whatever else the printer would write by that name: an item, the data type that a constructor may
/// settled once and its later pops are not logged. The randomized tests at the end of this file
/// settling the whole context per print made it quadratic in the nesting). A print of a term that mentions a binder that is not
/// shown does cost the context: every level outside the innermost such binder ([`LiveScope::name_late`]). The names are a
/// sorts later; and whether the spelling is the binder's own current name (else one it shadows).
/// take next, ARE or have as a prefix (`x` shadowed thirteen deep takes `x13`, suffix 3 of a
/// than only when a printed term mentions it — when not hidden and either writable or proper.
/// the claiming binder's level, reversed so that of two claims of one age the OUTER binder's
/// What a [`LiveScope`] needs to know of one binder. It is SHOWN — takes a name now rather
/// What a [`LiveScope`] tells a print of its binders (`antt_text::copy::Variables`), of the fields that it reads: a print holds `taken`
/// What a print is told of the context's variables beside their names (`Copier::term_under`'s `hidden` and `written`): what else
/// What is hidden in a text that stands over the first binders of a context and is read under all of them (`Copier::term_under`'s `hidden`). A later binder whose name
/// writable binder owns its plain spelling (a nest of shadowing `x`) or the arrivals are not
/// written (`λ _` under `(x : A) → …`); the whole family when a WRITTEN binder arrives or
impl antt_text::copy::Variables for Known<'_> {
impl Later {
impl<'g> LiveScope<'g> {
mod random {
pub struct LiveBinder {
pub struct LiveMark {
pub struct LiveScope<'g> {
pub type Beside<'a> = (&'a [Arc<str>], antt_text::copy::Written<'a>);
struct Known<'a> {
struct Later {
struct LiveSlot {
type Claim = (u64, std::cmp::Reverse<usize>, bool);
use antt_terms::syntax::TmId;
use antt_text::copy::Copier;
use antt_text::print::Names;
use crate::hash::Map;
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
