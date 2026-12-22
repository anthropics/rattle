






                        "data" => { data = true; self.homes.entry(w[k + 1].into()).or_insert(m.clone()); }
                        "record" => { self.homes.entry(w[k + 1].into()).or_insert(m.clone()); }
                        "use" | "mod" | "open" | "ruleset" => {}
                        else if !crate::base::open_module(w[k + 1]) { brought.push((x.to_string(), w[k + 1].to_string())) }
                        if let Some((_, y)) = x.split_once(" as ") { self.homes.entry(y.trim().into()).or_insert(m.clone()); }
                        x => if !l.starts_with(' ') { self.homes.entry(x.into()).or_insert(m.clone()); },
                    ["#labels", a, b] => if let Some(c) = find(a) { n.labels.insert(c, b.split(' ').filter(|x| !x.is_empty()).map(String::from).collect()); },
                    [a, b, ..] => if based.contains(a) || n.taken.insert(b.into()) || matches!(b, "some" | "none") || n.brought.remove(b) && n.homes.remove(b).is_some() { if let Some(c) = find(a) { n.own[c as usize] = b.into() } } else { eprintln!("names: the base has taken {b}, the name of {a}") },
                    _ => {}
                    continue;
                    cs.push(match w.as_str() { "hom" | "map" | "embedding" | "function" => "f".into(), "equiv" | "iso" | "homeomorph" | "equivalence" => "e".into(), "functor" => "F".into(), "trans" => "τ".into(), w => w.chars().take(1).filter(|c| c.is_ascii_lowercase() && !"abcdhijkmnxyz".contains(*c)).collect() });
                    cs.retain(|x| !x.is_empty()); cs.extend(["s", "t", "x"].map(String::from))
                    for x in list.split(',').map(str::trim).filter(|x| !x.is_empty()) {
                    if let Some(i) = w.iter().position(|&x| x == ":") { for x in &w[..i] { self.homes.entry(x.to_string()).or_insert(m.clone()); self.ctors.insert(x.to_string()); } }
                    let mut list = w[k + 3..].join(" ");
                    let w = words(user(show(c)).last().unwrap()).pop().unwrap_or_default();
                    match w[k] {
                    while let Some(more) = lines.next_if(|x| x.starts_with(' ')) { list.push_str(more) }
                    }
                    }
                continue;
                continue;
                cs.extend(["a", "b", "c", "d", "x", "y", "z", "w"].map(String::from));
                cs.extend(row.split(' ').filter(|x| !x.is_empty()).map(String::from));
                else if w.len() > 1 { w.iter().map(initial).collect() } else { w.first().map_or("i".into(), |x| x.chars().take(if x.len() < 6 { 5 } else { 3 }).collect()) };
                else { (4..).map(|k| marked(c, &s, k)).find(|x| !self.taken.contains(x)).unwrap() };
                first(&mut taken, &mut cs.into_iter())
                if !l.starts_with(' ') { data = false }
                if k > 0 && w[k - 1] == "pub" && w.len() > k + 1 && (!l.starts_with(' ') || !data) {
                if let (true, N::Const(c, _)) = (raw(i) == "self", cx.n(class(i).0)) {
                if let Some(k) = a.strip_prefix("TrFound.") { let f = n.found.get_mut().unwrap(); f.0.insert(k.into(), b.into()); f.1.insert(b.into()); continue }
                if n.own[p as usize].is_empty() { None } else { Some((i, p)) }
                if w.get(k) == Some(&"from") && w.get(k + 2) == Some(&"use") {
                if w.is_empty() || w[0].starts_with("--") { continue }
                let (h, w) = (parent.map_or(String::new(), |p| format!("{}-", n.own[p.1 as usize])), cause(c));
                let k = w.iter().take_while(|x| matches!(**x, "instance" | "pattern" | "unfoldable" | "abbrev" | "axiom" | "pub")).count();
                let mut cs: Vec<String> = vec![];
                let p = find(&whole[..private + i].join(".")).or_else(|| find(&cs[..i].join(".")))?;
                let row = match cx.head_const(t).map(show) { Some("List") => "l l'", Some("Nat" | "Int") => "n m k", Some("Set" | "Finset" | "Multiset") => "s t", Some("Option") => "o", Some("Real" | "Complex") => "x y z", None if matches!(cx.n(t), N::Pi(..)) => "f g", None if matches!(cx.n(t), N::Sort(_)) => "p q", _ => "" };
                let s = (1..).map(|k| if k == 1 && !w.is_empty() { s.clone() } else { format!("{s}_{k}") }).find(|x| !n.taken.contains(x)).unwrap();
                let s = (1..).map(|k| if k == 1 { s.clone() } else { format!("{s}_{k}") }).find(|x| !n.taken.contains(x)).unwrap();
                let s = format!("{h}{kind}{}{w}", if w.is_empty() { "" } else { "_" });
                let s = format!("{}-{kind}", n.own[u as usize]);
                let Some((a, b)) = l.split_once('\t') else { continue };
                let t = cx.local_type(xs[i]);
                let w: Vec<&str> = l.split('\t').collect();
                let w: Vec<&str> = l.split_whitespace().collect();
                m => { let mut v = vec![]; m.map(|x, _| { v.push(x); x }); todo.extend(v.iter().rev()) }
                match find(a) { Some(c) if !n.own[c as usize].is_empty() => {} c => if n.taken.insert(b.into()) { if let Some(c) = c { n.own[c as usize] = b.into() } } }
                match w[..] {
                n.give(c, s);
                n.give(c, s);
                N::Const(g, _) => { let m = env().binders(decl(g).ty); todo.extend(ys.iter().enumerate().filter(|a| m.get(a.0).is_none_or(|b| b.1 == Bi::Explicit)).map(|a| *a.1).rev()) }
                N::Local(..) => { if let Some(k) = xs.iter().position(|&x| x == f) { if bs[k].1 != Bi::Inst && !about.contains(&k) { about.push(k) } } todo.extend(ys.iter().rev()) }
                None => cs.iter().enumerate().map(|(i, x)| { let x = clean(x.trim_start_matches('_')); if i + 1 < cs.len() || x.starts_with(|c: char| c.is_ascii_uppercase()) { x } else if sort[c as usize] { capital(&x) } else { snake(&x) } }).collect::<Vec<_>>().join("-"),
                Some((i, p)) => format!("{}-{}", n.own[p as usize], cs[i..].iter().map(|x| { let x = clean(x.trim_start_matches('_')); if sort[c as usize] { capital(&x) } else { snake(&x) } }).collect::<Vec<_>>().join("-")),
                }
                }
                }
                }
                } else if data && l.starts_with("  ") && !l.starts_with("   ") {
            Bound::Data => {
            Bound::Proof => first(&mut taken, &mut std::iter::repeat_with(|| { k += 1; format!("h{}", sub(k)) })),
            Bound::Proof if hyps == 1 => first(&mut taken, &mut std::iter::once("h".into())),
            Bound::Type => first(&mut taken, &mut ["A", "B", "C", "D", "E", "F"].iter().map(|x| x.to_string())),
            cs.push(format!("{s}{}", a.as_str()))
            cs.push(format!("{t}{about}"))
            for l in std::fs::read_to_string(&t).unwrap_or_else(|e| panic!("{t}: {e}")).lines() {
            for l in std::fs::read_to_string(t).unwrap_or_default().lines() {
            for u in us { if casts.contains(&u) { let o = owner(c); let x = users.entry(u).or_insert(Some(o)); if *x != Some(o) { *x = None } } }
            fuel -= 1;
            if !crate::base::open_module(&m) { continue }
            if !n.own[c as usize].is_empty() { continue }
            if !own.is_empty() { n.modules.push(own.into()); continue }
            if based.contains(show(c)) { continue }
            if based.contains(show(c)) { n.own[c as usize] = s } else { n.give(c, s) }
            if c[0] == "Base" || c[0] == "Check" { c[0].push('\'') }
            if crate::dec_arith::ADAPTER.iter().any(|a| a.1.split(' ').any(|x| x == show(c))) && e.modules[decl(c).module as usize].name.starts_with("Tr") { n.own[c as usize].push('ʷ') }
            if cx.level(e) == 0 { continue }
            if cx.nodes.len() > 2_000_000 { cx = Cx::default() }
            if fuel == 0 { break }
            if let (Some(kind), Some(&Some(u))) = (cast_kind(c), users.get(&c)) { if !n.own[u as usize].is_empty() {
            if let Kind::Def(v, _) = d.kind { us.extend(e.constants(v)) }
            if let Some(a) = ATOMS.iter().find(|a| a.0 == show(c)) { n.own[c as usize] = a.1.into() }
            if let Some(kind) = cast_kind(c) {
            if low || next { o.push('_') }
            if matches!(d.kind, Kind::Thm(_)) { continue }
            if matches!(decl(c).kind, Kind::Ctor { ind, .. } if matches!(&decl(ind).kind, Kind::Ind(i) if i.fields.is_none() && (i.params > 0 || !decl(ind).levels.is_empty()))) { n.ctors.insert(n.own[c as usize].clone()); }
            if parents.contains(&m.name) { c.push("Root".into()) }
            if w.get(7) == Some(&"con") && w[2] != "fields" { n.ctors.insert(w[3].into()); }
            if w.len() > 4 && w[1] == "generic" && w[2] == "main" { based.insert(w[0].into()); }
            if w.len() > 4 && w[2] != "fields" && !w[3].starts_with('.') { n.homes.entry(w[3].into()).or_insert(w[4].into()); }
            if w.len() > 4 && w[2] == "twin" && w[4] != "-" { twins.push(w[0].to_string()) }
            if x.contains('◌') { for p in x.split('◌').filter(|p| !p.is_empty()) { n.taken.insert(p.into()); } }
            let (f, ys) = cx.spine(e);
            let (mut data, mut lines) = (false, text.lines().peekable());
            let all = words(user(show(c)).last().unwrap());
            let cs = user(show(c));
            let d = decl(c);
            let d = decl(c);
            let has = |x: &str| all.iter().any(|y| y == x);
            let known = TAGS.split(' ').filter_map(|p| p.split_once('=')).find(|p| p.0 == whole || w.last().is_some_and(|x| p.0.strip_prefix('-') == Some(x) && kinds[i] != Bound::Proof));
            let low = i > 0 && (cs[i - 1].is_ascii_lowercase() || cs[i - 1].is_ascii_digit());
            let m = format!("ml.{}", f.strip_prefix(&src).unwrap().with_extension("").to_str().unwrap().replace('/', "."));
            let mut c: Vec<String> = components(&m.name).iter().map(|x| { let x = clean(x); if matches!(x.as_str(), "Lib" | "Root" | "Prim" | "ml" | "std" | "native") || n.keywords.contains(x.as_str()) { x + "'" } else { x } }).collect();
            let mut t = cx.import(d.ty, &[], &[]);
            let mut us = e.constants(d.ty);
            let next = i > 0 && i + 1 < cs.len() && cs[i - 1].is_ascii_uppercase() && cs[i + 1].is_ascii_lowercase();
            let own = match m.name.as_str() { "TrOmega" => "Solve.Omega", "TrRing" => "Solve.Ring", "TrLin" => "Solve.Linear", "TrField" => "Solve.Field", "TrLogic" => "Solve.Logic", "TrInt" => "Solve.Int", "TrAbel" => "Solve.Abel", "TrShut" => "Solve.Shut", "TrNeeds" => "Solve.Needs", "LinkReal" => "LinkLaws.Real", "LinkField" => "LinkLaws.Field", "TrComplex" => "Solve.Complex", "TrOv" => "Solve.Overrides", "TrNote" => "Solve.Notation", _ => "" };
            let parent = (1..cs.len()).rev().find_map(|i| {
            let primed = format!("{s}'");
            let private = whole.len() - cs.len() - whole.iter().position(|&x| x == "_@").map_or(0, |i| whole.len() - i);
            let s = match parent {
            let s = match x { 'B' => 'ℬ', 'E' => 'ℰ', 'F' => 'ℱ', 'H' => 'ℋ', 'I' => 'ℐ', 'L' => 'ℒ', 'M' => 'ℳ', 'R' => 'ℛ', x => char::from_u32(0x1d49c + x as u32 - 'A' as u32).unwrap() };
            let t: String = if all[0] == "decidable" { "d".into() } else if has("action") && kinds[i] != Bound::Proof { "act".into() } else if let Some(p) = known { p.1.into() }
            let text = std::fs::read_to_string(&f).unwrap();
            let w: Vec<&str> = l.split('\t').collect();
            let whole = components(show(c));
            match cx.n(f) {
            n.by_name.insert(n.own[c as usize].clone(), c);
            n.module_ids.insert(m.name.clone(), n.modules.len() as u32);
            n.modules.push(c.join("."));
            n.taken.insert(x.clone());
            o.push(c.to_ascii_lowercase())
            o[j] = first(&mut taken, &mut std::iter::once(if fits { row[k].into() } else if digit { w.clone() } else { format!("{w}{}", sub(k + 1)) }))
            s = if decl(c).range.is_some() && !show(c).starts_with("_private") && !self.taken.contains(&primed) { primed }
            sort[c as usize] = matches!(cx.n(t), N::Sort(_));
            while let N::Pi(_, b) = cx.n(t) { t = b }
            while let Some(l) = lines.next() {
            || matches!(c as u32, 0x590..=0x8ff | 0x200b..=0x200f | 0x2028..=0x202e | 0x2060..=0x206f | 0xfb1d..=0xfdff | 0xfe00..=0xfe0f | 0xfe70..=0xfeff | 0xad);
            }
            }
            }
            }
            }
            }
            } }
            });
            };
        (n, based)
        .flat_map(|&c| unprimed(c).into_iter().zip(fields(c)).filter(|p| p.0 != p.1).map(move |p| format!("{}\t{}\t{}\n", names().own[c as usize], p.0, p.1))).collect()
        // A cast that one declaration names is called after it.
        // A constant of the base keeps its generated name only as a stem.
        // A module with children keeps its own text in a child.
        // Constants that were written, and those that Lean made for them
        // TR_CASTS: the names that casts were given before
        all.sort_by(|&a, &b| (show(a).starts_with("_private"), show(a).len(), show(a)).cmp(&(show(b).starts_with("_private"), show(b).len(), show(b))));
        f.0.insert(key.into(), name.clone()); f.1.insert(name);
        for &c in &all {
        for &c in &ask {
        for &c in &every {
        for &c in every.iter().filter(|c| !casts.is_empty() && !casts.contains(c)) {
        for (k, &j) in all.iter().enumerate() {
        for (x, m) in brought { if !self.homes.contains_key(&x) { self.brought.insert(x.clone()); self.homes.insert(x, m); } }
        for b in ns { let s = show(b); if s.starts_with(['u', 'v', 'w', 'ℓ']) || s.len() < 4 { avoid.insert(binder(s)); avoid.insert(names().param(s)); } }
        for c in cs { if !nm.reserved.contains(&c) && taken.insert(c.clone()) { return c } last = c }
        for f in files {
        for f in files { for w in std::fs::read_to_string(f).unwrap_or_default().split(|c: char| c.is_whitespace() || "(){},.;".contains(c)) { if w.contains('◌') { n.reserved.extend(w.split('◌').map(String::from)) } } }
        for l in std::fs::read_to_string(format!("{base}/NAMES.tsv")).unwrap_or_default().lines().skip(1) {
        for m in &e.modules {
        for m in e.modules.iter().map(|m| &m.name) { let c = components(m); for i in 1..c.len() { parents.insert(c[..i].join(".")); } }
        for x in ["Discrete", "Ordering", "dite", "ite"] { n.homes.remove(x); }
        for x in crate::note::names() { if !x.3.is_empty() { n.homes.insert(x.0.into(), x.3.into()); } else if x.1.is_some() { n.homes.remove(x.0); } n.taken.insert(x.0.into()); for p in x.0.split('◌').filter(|p| !p.is_empty()) { n.taken.insert(p.into()); } }
        for x in crate::note::names() { if let (Some(c), true) = (x.1, x.3.is_empty()) { n.by_name.insert(x.0.into(), c); if x.2 { n.own[c as usize] = x.0.into() } } }
        for x in crate::note::names() { if x.0.contains('◌') { n.reserved.extend(x.0.split('◌').map(String::from)) } }
        for x in KEYWORDS.split(' ').chain(KEPT.split(' ')) { n.taken.insert(x.into()); }
        for x in n.homes.keys() {
        for x in PRIM.split(' ') { n.homes.entry(x.into()).or_insert("Prim".into()); }
        for x in twins { if n.brought.remove(&x) { n.homes.remove(&x); } }
        if !about.is_empty() {
        if !all.is_empty() { eprintln!("names: {} constants aren't in the table, for example {}", all.len(), show(all[0])) }
        if !o[i].is_empty() { continue }
        if !o[i].is_empty() || inst(i) { continue }
        if !pattern.is_empty() { s.extend(pattern.trim_end_matches('_').chars().map(|x| if x == '0' { '⁰' } else { 'ˢ' })) }
        if !self.parts.read().unwrap().contains_key(&s) { self.parts.write().unwrap().insert(s.clone(), c); }
        if all.len() < every.len() { for &c in &all { let cs = user(show(c)); ask.extend((1..cs.len()).filter_map(|i| find(&cs[..i].join(".")))) } ask.sort(); ask.dedup(); }
        if c.is_ascii_uppercase() {
        if c.windows(4).any(|w| w[0].is_ascii_lowercase() && (w[1].is_ascii_lowercase() && w[2].is_ascii_uppercase() || w[1].is_ascii_uppercase() && w[2].is_ascii_lowercase()) && w[3].is_ascii_lowercase()) && c[0].is_ascii_lowercase() { s = snake(&s) }
        if cx.level(e) == 0 || !seen.insert(e) { continue }
        if law { let mut s = format!("{}'", r[k]); while was.contains(&s) || r.contains(&s) { s.push('\'') } r[k] = s }
        if let (Some(x @ 'A'..='Z'), "CategoryTheory.Category" | "CategoryTheory.SmallCategory" | "CategoryTheory.LargeCategory") = (a.next(), show(c)) {
        if let Kind::Def(v, _) | Kind::Opaque(v) = d.kind { ns.extend(env().bound(v)) }
        if let N::Local(..) = cx.n(e) { if let Some(k) = xs.iter().position(|&x| x == e) { used[k] = true } } else { cx.n(e).map(|x, _| { todo.push(x); x }); }
        if let Ok(t) = std::env::var("TR_CASTS") {
        if let Ok(t) = std::env::var("TR_NAMES") {
        if let Some((a, b)) = s.rsplit_once('_') { if !a.is_empty() && !b.is_empty() && b.len() < 3 && b.bytes().all(|x| x.is_ascii_digit()) { s = format!("{a}{}", sub(b.parse().unwrap())) } }
        if let Some(k) = w.iter().position(|x| x == "with").filter(|&k| k > 0) { w.truncate(k) }
        if let Some(m) = crate::base::twin_home(name) { return Some(m.into()) }
        if let Some(m) = self.homes.get(name) { return Some(m.clone()) }
        if odd { '_' } else if c == '′' { '\'' } else { c }
        if pattern.is_empty() && matches!(part, "" | "main" | "form") { return s }
        if s == "Ω" { s = "Ω₀".into() }
        if s.is_empty() { s = "x".into() }
        if s.is_empty() || s == "_" { s = "x".into() }
        if s.starts_with(|c: char| c.is_ascii_digit() || c == '\'' || c == '?') { s = format!("x{s}") }
        if self.keywords.contains(s.as_str()) { s.push('\'') }
        if self.taken.contains(&s) {
        if TOLD.with_borrow(|t| t.contains(&s)) { return s }
        if w.len() > 1 && matches!(w[0].as_str(), "is" | "has") { w.remove(0); }
        if want[i].is_empty() || !o[i].is_empty() { continue }
        let (h, args) = class(i);
        let (mut about, mut todo): (Vec<usize>, Vec<E>) = (vec![], args.iter().enumerate().filter(|a| modes.get(a.0).is_none_or(|b| b.1 == Bi::Explicit)).map(|a| *a.1).rev().collect());
        let (mut based, mut twins): (Set<String>, Vec<String>) = Default::default();
        let (mut files, mut brought) = (vec![], vec![]);
        let (mut n, based) = Names::start(base);
        let (w, all) = (&want[i], (i..n).filter(|&j| want[j] == want[i]).collect::<Vec<_>>());
        let about: String = about.iter().filter(|k| short(k)).take(if modes.iter().filter(|b| b.1 == Bi::Explicit).count() > 2 { 1 } else { 2 }).map(|&k| o[k].as_str()).collect();
        let bare: Vec<String> = n.ctors.iter().filter(|x| !x.contains('-')).cloned().collect();
        let c = self.by_name.get(name).copied().or_else(|| self.parts.read().unwrap().get(name).copied())?;
        let c: Vec<char> = s.chars().collect();
        let casts: Set<Name> = all.iter().copied().filter(|&c| show(c).contains(".cast_") && cast_kind(c).is_some()).collect();
        let d = decl(x);
        let digit = w.ends_with(|c: char| c.is_ascii_digit() || ('₀'..='₉').contains(&c) || c == '\'');
        let e = env();
        let every: Vec<Name> = e.modules.iter().flat_map(|m| m.decls.iter().copied()).collect();
        let fits = all.len() <= row.len() && row[..all.len()].iter().all(|x| !taken.contains(*x));
        let initial = |x: &String| x.chars().take(if x.len() == 2 && x.ends_with(|c: char| c.is_ascii_digit()) { 2 } else { 1 }).collect::<String>();
        let law = find(&format!("{}.{}", show(structure), show(f))).is_some_and(|p| matches!(decl(p).kind, Kind::Thm(_)) && !decl(p).instance);
        let modes = env().binders(decl(c).ty);
        let mut a = about.chars();
        let mut all: Vec<Name> = every.iter().copied().filter(|&c| n.own[c as usize].is_empty()).collect();
        let mut ask = all.clone();
        let mut cs: Vec<String> = if raw(i) == "self" { vec!["i".into()] } else { vec![] };
        let mut cx = Cx::default();
        let mut f = self.found.write().unwrap();
        let mut files = vec![];
        let mut fuel = 200;
        let mut last = String::new();
        let mut n = Names { keywords: KEYWORDS.split(' ').collect(), ..Default::default() };
        let mut ns = env().bound(d.ty);
        let mut parents: Set<String> = Set::default();
        let mut s = clean(&user(hint).join("_"));
        let mut s = self.own[c as usize].clone();
        let mut s = snake(&clean(user(field).last().unwrap()));
        let mut sort = vec![false; e.names.len()];
        let mut users: Map<Name, Option<Name>> = Map::default();
        let mut w = words(user(show(c)).last().unwrap());
        let N::Const(c, _) = cx.n(h) else { o[i] = first(&mut taken, &mut std::iter::once("inst".into())); continue };
        let name = (1..).map(|k| if k == 1 { stem.clone() } else { format!("{stem}_{k}") }).find(|x| !self.taken.contains(x) && !f.1.contains(x) && !self.parts.read().unwrap().contains_key(x)).unwrap();
        let odd = "(){}⦃⦄.;,@\"◌-".contains(c) || c.is_whitespace() || c.is_control()
        let owner = |mut c: Name| { while decl(c).range.is_none() || show(c).rsplit('.').next().unwrap().starts_with('_') { match show(c).rsplit_once('.').and_then(|p| find(p.0)) { Some(p) => c = p, None => break } } c };
        let row: &[&str] = match w.as_str() { "x" => &["x", "y", "z", "w"], "a" => &["a", "b", "c", "d"], _ => &[] };
        let short = |k: &usize| o[*k].chars().filter(|c| *c != '\'' && !('₀'..='₉').contains(c)).count() <= 2;
        let src = std::path::Path::new(base).join("src");
        let stem = format!("{user}-{}", snake(key.rsplit_once("-found_").unwrap().0.rsplit('-').next().unwrap()));
        let user = match user.rsplit_once("-proof_") { Some((a, b)) if b.bytes().all(|x| x.is_ascii_digit()) => a, _ => user };
        let whole = w.join("_");
        loop { last.push('\''); if taken.insert(last.clone()) { return last } }
        match c { '«' => deep = true, '»' => deep = false, '.' if !deep => { r.push(&s[from..i]); from = i + 1 } _ => {} }
        match part { "" | "main" | "form" => {} "code" | "eqn" => s.push('ᵖ'), "data" => s.push('ᴰ'), "con" if matches!(decl(c).kind, Kind::Ctor { ind, .. } if crate::ind::as_data(ind)) => s.push('ᴰ'), p => { s.push('-'); s.push_str(&p.replace("aux", "lemma_").replace("vcode", "code").replace("vinj", "code_inj")) } }
        n
        n.ctors.extend("yes no refl ∣◌∣₁ squash₁ some none inl inr true false nil cons [] ◌∷◌".split(' ').map(String::from));
        n.own = vec![String::new(); e.names.len()];
        n.reserved = KEYWORDS.split(' ').chain(RESERVED.split(' ')).map(String::from).collect();
        n.reserved.extend(bare);
        n.scan(base);
        o[i] = first(&mut taken, &mut cs.into_iter())
        o[i] = match kinds[i] {
        s
        s
        s
        s = s.trim_start_matches('_').into();
        self.own[c as usize] = s;
        self.taken.insert(s.clone());
        Some(format!("ml.{}", crate::table::client_module(decl(c).module, self.module_at(decl(c).module))))
        thread_local!(static TOLD: std::cell::RefCell<Set<String>> = Default::default());
        TOLD.with_borrow_mut(|t| t.insert(s.clone()));
        walk(&src.join("Base"), &mut files);
        walk(&std::path::Path::new(base).join("notation"), &mut files);
        walk(&std::path::Path::new(base).join("src"), &mut files);
        while let Some(e) = todo.pop() {
        while self.reserved.contains(&s) { s.push('\'') }
        while self.taken.contains(&s) { s.push('\'') }
        while w.len() > 1 && matches!(w[w.len() - 1].as_str(), "class" | "space" | "struct" | "category" | "like" | "inf" | "sup" | "top" | "bot" | "action" | "set" | "of") { w.pop(); }
        || bs[i].1 != Bi::Explicit && raw(i) == "x" && { let mut t = cx.local_type(xs[i]); while let N::Pi(_, b) = cx.n(t) { t = b } cx.head_const(t).is_some_and(|c| decl(c).class) }));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else { cs.push(if kinds[i] == Bound::Proof { "h" } else { "inst" }.into()) }
        } else { o.push(c) }
    (0..n).map(|i| (o[i].clone(), if codes[i].is_empty() && kinds[i] == Bound::Type { code_of(&o[i]) } else { codes[i].clone() }, anon[i])).collect()
    // An instance: a letter for its class, then what it is about.
    /// By Lean's name; empty if it is no constant.
    /// Names that the base only uses: the table may have them.
    /// pattern: "" or a sign for each level, 0 or _. part: main, form, code, or a word that is put behind a dash.
    /// The AnTT path of a Lean module, without the ml. in front.
    /// The casts' names, for the next run.
    /// The constant whose item declares this name.
    /// The key CLASS-found_HASH takes its name from its first user.
    /// The names of the lemmas for proofs of classes, by their keys; and all of them.
    /// The names that the base declares, then those that it imports from outside.
    /// The names that the base has, and the constants that it has by hand.
    /// The whole module of a name that is written by hand.
    /// The whole module of an AnTT name that the base or item gave.
    /// What no readable binder is called.
    ["cast", "via"].into_iter().find(|&x| x == k)
    brought: Set<String>,
    by_name: Map<String, Name>,
    c
    ctors: Set<String>,
    else if k < 3 || k < 5 && base.ends_with(|c: char| c == '\'' || ('₀'..='₉').contains(&c)) { format!("{base}{}", "'".repeat(k)) }
    else { format!("{}{}", base.trim_end_matches('\''), sub(k)) }
    env().modules.iter().flat_map(|m| &m.decls).filter(|&&c| matches!(&decl(c).kind, Kind::Ind(i) if i.fields.is_some()) && crate::base::all(c).is_empty())
    fn build(base: &str) -> Names {
    fn give(&mut self, c: Name, mut s: String) {
    fn scan(&mut self, base: &str) {
    fn start(base: &str) -> (Names, Set<String>) {
    for &x in &block {
    for (i, &c) in cs.iter().enumerate() {
    for (i, c) in s.char_indices() {
    for (k, &f) in fs.iter().enumerate() {
    for (k, &f) in raw.iter().enumerate() { let mut s = given.map_or_else(|| names().label(show(f)), |l| l[k].rsplit('|').next().unwrap().into()); while r.contains(&s) || kept.contains(&s) || names().keywords.contains(s.as_str()) { s.push('\'') } r.push(s) }
    for i in 0..n {
    for i in 0..n {
    for i in 0..n {
    for i in 0..n { if !want[i].is_empty() && count(&want[i]) == 1 { taken.insert(want[i].clone()); o[i] = want[i].clone() } }
    for k in [Bound::Data, Bound::Type, Bound::Proof] { for x in telescope(&cx, &xs, r, &bs, &vec![k; xs.len()], None) { kept.insert(x.0); kept.insert(x.1); } }
    for p in v { if p.is_dir() { walk(&p, out) } else if p.extension().is_some_and(|x| x == "antt") { out.push(p) } }
    for x in &mut r { while avoid.contains(x) { x.push('\'') } }
    format!("{s}-{}", &format!("{:016x}", h.rotate_left(29))[..digits])
    found: RwLock<(Map<String, String>, Set<String>)>,
    homes: Map<String, String>,
    if c[0] == "_private" { if let Some(i) = c.iter().position(|&x| x == "«0»" || x == "0") { c.drain(..=i); } }
    if h.len() != 6 || !h.bytes().all(|b| b.is_ascii_hexdigit()) || decl(c).range.is_some() { return None }
    if hint == "self" { return "s".into() }
    if hint.starts_with("inst") { return "i".into() }
    if let [b'x', d @ b'0'..=b'9'] = hint.as_bytes() { return format!("x{}", sub((d - b'0') as usize)) }
    if let Some(i) = c.iter().position(|&x| x == "_@") { c.truncate(i.max(1)) }
    if let Some(l) = names().labels.get(&structure).filter(|l| l.len() == r.len()) { for (x, l) in r.iter_mut().zip(l) { if let Some((_, p)) = l.split_once('|') { *x = p.into() } } }
    if let Some(r) = names().made.read().unwrap().get(&structure) { return r.clone() }
    if n.ctors.contains(s) { return !matches!(s, "zero" | "suc") }
    if numbered { format!("{base}{}", sub(k)) } else if k <= row.len() { row[k - 1..k].into() }
    if own.is_empty() { return vec![] }
    if s.starts_with(|c: char| c.is_ascii_digit() || c == '?' || c == '\'' || c == '!') || s.starts_with("b'") && s.len() > 2 { format!("x{s}") } else { s }
    if s.trim_end_matches('\'').ends_with("-con") { return true }
    if s.trim_end_matches('\'').ends_with('ᴰ') { return n.parts.read().unwrap().get(s).is_some_and(|&c| matches!(decl(c).kind, Kind::Ctor { .. })) }
    k.map_or(String::new(), |&k| snake(&clean(user(show(k)).last().unwrap())).trim_end_matches('\'').into())
    keywords: Set<&'static str>,
    KNOWN[structure as usize].get_or_init(|| Box::new(labels(structure))).to_vec()
    labels: Map<Name, Vec<String>>,
    let (a, b) = (named(to), named(cx.local_type(x)));
    let (k, h) = show(c).rsplit('.').next()?.split_once('_')?;
    let (mut o, mut taken): (Vec<String>, Set<String>) = (vec![String::new(); n], Set::default());
    let (mut r, mut from, mut deep) = (vec![], 0, false);
    let (mut todo, mut seen): (Vec<E>, Set<E>) = (xs.iter().map(|&x| cx.local_type(x)).chain([r]).collect(), Set::default());
    let (n, nm) = (xs.len(), names());
    let (t, bs) = (cx.import(decl(structure).ty, &[], &[]), env().binders(decl(structure).ty));
    let (xs, r) = cx.open_pis(t, 1, bs.len());
    let (xs, to) = cx.open_pis(t, 1, env().binders(decl(c).ty).len());
    let anon: Vec<bool> = (0..n).map(|i| label(i).is_none() && bs[i].1 == Bi::Explicit && !used[i] && (blank(i) || raw(i) == "a" || raw(i) == "x" && kinds[i] == Bound::Proof)).collect();
    let apart: Vec<Name> = a.iter().filter(|k| !b.contains(k)).chain(b.iter().filter(|k| !a.contains(k))).copied().filter(|&k| decl(k).range.is_some() && !env().casts.contains(&k)).collect();
    let blank = |i: usize| raw(i).is_empty() || raw(i).chars().all(|c| c == '_') || raw(i) == "[anonymous]";
    let block = if matches!(decl(c).kind, Kind::Ind(_) | Kind::Ctor { .. } | Kind::Rec(_)) { env().block(c) } else { vec![c] };
    let c = level::item_mask(i).0;
    let class = |i: usize| { let mut t = cx.local_type(xs[i]); while let N::Pi(_, b) = cx.n(t) { t = b } cx.spine(t) };
    let codes: Vec<String> = (0..n).map(|i| if kinds[i] == Bound::Type && !o[i].is_empty() { first(&mut taken, &mut std::iter::once(code_of(&o[i]))) } else { String::new() }).collect();
    let count = |s: &str| want.iter().filter(|w| *w == s).count();
    let cs: Vec<char> = s.chars().collect();
    let first = |taken: &mut Set<String>, cs: &mut dyn Iterator<Item = String>| -> String {
    let given = names().labels.get(&structure).filter(|l| l.len() == raw.len());
    let h = show(c).bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
    let hyps = (0..n).filter(|&i| o[i].is_empty() && !inst(i) && kinds[i] == Bound::Proof).count();
    let inst = |i: usize| bs[i].1 == Bi::Inst || bs[i].1 != Bi::Explicit && matches!(cx.n(class(i).0), N::Const(c, _) if decl(c).class);
    let k = apart.iter().filter(plain).find(|&&k| sealed(k)).or(apart.iter().find(plain)).or(apart.first());
    let Kind::Ind(i) = &decl(structure).kind else { crate::fail!("names", "{} is no structure", show(structure)) };
    let Kind::Ind(Ind { fields: Some(fs), .. }) = &decl(structure).kind else { return r };
    let label = |i: usize| labels.as_ref().and_then(|l| l.1.get(i.checked_sub(l.0)?));
    let made = |i: usize| label(i).is_none() && (anon[i] || blank(i) || raw(i) == "self" || raw(i).trim_start_matches('_').starts_with("inst") || raw(i) == "a" && kinds[i] == Bound::Proof || (bs[i].1 == Bi::Inst && raw(i).chars().count() > 2 && !raw(i).starts_with('h')
    let mut avoid: Set<String> = Set::default();
    let mut c = components(s);
    let mut cx = Cx::default();
    let mut cx = Cx::default();
    let mut k = 0;
    let mut kept: Set<String> = Set::default();
    let mut o = String::new();
    let mut r = pick(&["ℓ", "κ", "μ", "ν"]).or_else(|| pick(&["ℓ", "ℓ'", "ℓ''"])).unwrap_or_else(|| (1..=n).map(|k| format!("ℓ{}", sub(k))).collect());
    let mut r = unprimed(structure);
    let mut r = unprimed(structure);
    let mut r: Vec<String> = vec![];
    let mut used = vec![false; n];
    let mut v: Vec<_> = r.flatten().map(|e| e.path()).collect();
    let n = names();
    let n = own.len();
    let named = |e: E| { let (mut r, mut todo, mut seen) = (vec![], vec![e], Set::default()); while let Some(e) = todo.pop() { if !seen.insert(e) { continue } match cx.n(e) { N::Const(k, _) => if !r.contains(&k) { r.push(k) }, N::Local(..) => {} m => { let mut v = vec![]; m.map(|y, _| { v.push(y); y }); todo.extend(v.iter().rev()) } } } r };
    let Ok(r) = std::fs::read_dir(d) else { return };
    let own = level::level_params(i);
    let pick = |xs: &[&str]| (n <= xs.len() && !xs[..n].iter().any(|x| avoid.contains(*x) || names().taken.contains(*x) || names().constant(x).is_some())).then(|| xs[..n].iter().map(|x| x.to_string()).collect::<Vec<_>>());
    let plain = |k: &&Name| !decl(**k).instance && decl(**k).proj.is_none() && !env().heads.contains(k) && !env().bundled.contains(k);
    let raw = |i: usize| show(bs[i].0);
    let raw: Vec<Name> = match &i.fields { Some(f) => f.clone(), None => env().binders(decl(i.ctors[0]).ty)[i.params..].iter().map(|b| b.0).collect() };
    let row = if base == "i" { "jkl" } else { "" };
    let s: String = s.chars().filter(|c| !"«»✝".contains(*c)).map(|c| {
    let Some(&x) = xs.last() else { return String::new() };
    let t = cx.import(decl(c).ty, &[], &[]);
    let want: Vec<String> = (0..n).map(|i| match label(i) { Some(l) => nm.param(l), None => if made(i) { String::new() } else { nm.param(raw(i)) } }).collect();
    let was = r.clone();
    made: RwLock<Map<Name, Vec<String>>>,
    module_ids: Map<String, u32>,
    modules: Vec<String>,
    names().made.write().unwrap().insert(structure, r.clone());
    names().param(match hint.rsplit_once('_') { Some((a, b)) if !a.is_empty() && !b.is_empty() && b.bytes().all(|x| x.is_ascii_digit()) => a, _ => hint })
    o
    own.into_iter().zip(r).collect()
    own: Vec<String>,
    parts: RwLock<Map<String, Name>>,
    pub fn casts(&self) -> String { env().modules.iter().flat_map(|m| &m.decls).filter(|&&c| cast_kind(c).is_some()).map(|&c| format!("{}\t{}\n", show(c), self.own[c as usize])).chain({ let mut v: Vec<String> = self.found.read().unwrap().0.iter().map(|(k, x)| format!("TrFound.{k}\t{x}\n")).collect(); v.sort(); v }).collect() }
    pub fn constant(&self, name: &str) -> Option<Name> { self.by_name.get(name).copied().or_else(|| self.parts.read().unwrap().get(name).copied()) }
    pub fn found(&self, key: String) -> String { self.found.read().unwrap().0.get(&key).cloned().unwrap_or(key) }
    pub fn home(&self, name: &str) -> Option<String> {
    pub fn is_found(&self, name: &str) -> bool { name.contains("-found_") || self.found.read().unwrap().1.contains(name) }
    pub fn item(&self, c: Name, pattern: &str, part: &str) -> String {
    pub fn label(&self, field: &str) -> String {
    pub fn module(&self, lean: &str) -> String { self.modules[self.module_ids[lean] as usize].clone() }
    pub fn module_at(&self, m: u32) -> &str { &self.modules[m as usize] }
    pub fn name_found(&self, key: &str, user: &str) {
    pub fn param(&self, hint: &str) -> String {
    pub fn part(&self, name: &str, c: Name) { if !self.parts.read().unwrap().contains_key(name) { self.parts.write().unwrap().insert(name.into(), c); } }
    r
    r
    r
    r
    r.push(&s[from..]);
    reserved: Set<String>,
    s.trim_end_matches('\'').ends_with(['⁰', 'ˢ']) && n.parts.read().unwrap().get(s).is_some_and(|&c| n.ctors.contains(&n.own[c as usize]))
    static KNOWN: std::sync::LazyLock<Vec<OnceLock<Box<Vec<String>>>>> = std::sync::LazyLock::new(|| env().names.iter().map(|_| OnceLock::new()).collect());
    taken: Set<String>,
    v.sort();
    while let Some(e) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! AnTT names for Lean's constants, binders, fields and modules.
/// A constructor of a data type, or of a copy of one: antt does not infer its type. A record's mk is no constructor.
/// A global by its whole path, where a binder hides it.
/// A law's label has a prime, so that T.law is the lemma.
/// base: the folder base, with the library's Base, SolverAdapter and Link in src (tables.sh). The names in TR_NAMES were given before, and stay.
/// labels: from this place on, the fields of a structure.
/// Legal, and the name of no global, constructor or keyword.
/// No further lemma gets a name, as no draft would declare it.
/// One prefix for each class. -word: a class of data whose name ends so.
/// s with so many digits of a hash of c's whole name.
/// The constructors that calls of reify name.
/// The k-th other name for a binder: a prime or a subscript.
/// The labels of a structure's fields, all different.
/// The name of the code of a type so named.
/// The names of a telescope and of its codes, and whether Lean's text names the binder. A name that Lean wrote goes first.
/// The names of an item's levels: ℓ κ μ ν as in std, else ℓ ℓ' ℓ'' or ℓ₁ ℓ₂ …
/// The same without the class in front, for the constructor's parameters.
/// The structure, the label without its prime, and with it.
/// What one side of a cast names and the other does not: a sealed definition, else another written one.
/// Without the private prefix and the macro scopes.
/// X.cast_HASH or X.via_HASH, as seal.rs declares them
const ATOMS: [(&str, &str); 4] = [("Solver.Expr.var", "atom"), ("Solver.Exp.nvar", "atomₙ"), ("Solver.Vec.vec", "atomᵥ"), ("Solver.Fm.atom", "atomₚ")];
const KEPT: &str = "atom atomₙ atomᵥ atomₚ ml std native Prim Lib some none inl inr true false zero suc nil cons lt eq gt sym ap subst U El Ω at only with out";
const KEYWORDS: &str = "data record deriving module where use mod pub package open as unfoldable abbrev axiom unfold unfolding ruleset mutual infix infixl infixr elim let in do λ Type 𝕀 𝔽 coe fcoe tcoe hcom com instance pattern syntax → × ↦ = | : [ ] ← ⊔ ∀ ∧ ∨ _";
const PRIM: &str = "rw rw⁻¹ simp search grw cc omega grind grind_qf hlevel assumption reify first_of cap V vin vproj in_s out_s Id refl J tr J' coerced Unit tt IsProp IsSet ⊥ absurd ¬◌ Dec yes no Discrete ∥◌∥₁ ∣◌∣₁ squash₁ ∥∥₁_rec Path";
const RESERVED: &str = "atom atomₙ atomᵥ atomₚ ml std native Prim Lib yes no refl tt zero suc true false some none inl inr rw simp omega grind hlevel assumption reify split at only with if then else out Id El Coded";
const TAGS: &str = "-monoid=m -group=g -ring=r -semiring=s -field=f -semifield=f -semigroup=sg -module=mod -algebra=alg -order=o -preorder=o -lattice=l -semilattice=l -metric=met topological_space=t measurable_space=ms measure_space=ms uniform_space=u normed_space=n inner_product_space=ip fintype=ft finite=fin fact=h ne_zero=nz nontrivial=nt nonempty=ne subsingleton=ss is_empty=emp countable=cnt inhabited=inh unique=uq char_p=ch s_mul=smul v_add=vadd set_like=sl fun_like=fl d_fun_like=fl equiv_like=el complete_space=cpl compact_space=cpt is_domain=dom is_scalar_tower=st s_mul_comm_class=sc number_field=nf preadditive=pa abelian=ab";
fn capital(s: &str) -> String { let mut c = s.chars(); match c.next() { Some(x) => format!("{}{}", x.to_ascii_uppercase(), c.as_str()), None => String::new() } }
fn cast_kind(c: Name) -> Option<&'static str> {
fn cause(c: Name) -> String {
fn clean(s: &str) -> String {
fn components(s: &str) -> Vec<&str> {
fn labels(structure: Name) -> Vec<String> {
fn marked(c: Name, s: &str, digits: usize) -> String {
fn unprimed(structure: Name) -> Vec<String> {
fn user(s: &str) -> Vec<&str> {
fn walk(d: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
fn words(s: &str) -> Vec<String> { snake(&clean(s)).split('_').filter(|w| !w.is_empty()).map(String::from).collect() }
impl Names {
pub enum Bound { Data, Type, Proof }
pub fn again(base: &str, k: usize, numbered: bool) -> String {
pub fn binder(hint: &str) -> String {
pub fn code_of(x: &str) -> String { if x.len() > 1 && x.bytes().take(2).all(|b| b.is_ascii_lowercase()) { format!("c_{x}") } else { format!("c{x}") } }
pub fn field(structure: Name, i: usize) -> String { fields(structure).swap_remove(i) }
pub fn fields(structure: Name) -> Vec<String> {
pub fn init(base: &str) { let _ = NAMES.set(Names::build(base)); }
pub fn is_ctor(s: &str) -> bool {
pub fn is_global(s: &str) -> bool { names().reserved.contains(s) }
pub fn levels(i: ItemId) -> Vec<(String, String)> {
pub fn module_of(i: ItemId) -> String { let m = decl(level::item_const(i).0).module; format!("ml.{}", crate::table::client_module(m, names().module_at(m))) }
pub fn moved_labels() -> String {
pub fn names() -> &'static Names { NAMES.get().unwrap() }
pub fn path(g: &str) -> Option<String> { names().home(g).map(|m| format!("{m}.{g}")) }
pub fn plain_fields(structure: Name) -> Vec<String> {
pub fn snake(s: &str) -> String {
pub fn sub(k: usize) -> String { k.to_string().chars().map(|c| char::from_u32(0x2080 + c as u32 - 48).unwrap()).collect() }
pub fn telescope(cx: &Cx, xs: &[E], r: E, bs: &[(Name, Bi)], kinds: &[Bound], labels: Option<(usize, Vec<String>)>) -> Vec<(String, String, bool)> {
pub static CLOSED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
pub struct Names {
static NAMES: OnceLock<Names> = OnceLock::new();
use crate::env::*;
use crate::level::{self, ItemId};
use crate::term::*;
use crate::util::*;
use std::sync::{OnceLock, RwLock};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
