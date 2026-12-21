
































                            .collect();
                            .filter(|n| !gone.is_some_and(|g| g.contains(*n)))
                            .filter(|n| mentioned(qualifier, n))
                            continue;
                            let _ = writeln!(out, "{line}");
                            || !seen_imports.insert(l.to_string()))
                        "{name}\tblocked-by:{}\t\t{}",
                        "{name}\thole\t{}\t{}",
                        "{name}\t{status}\t{}\t{}",
                        "{}: {}",
                        && !l.contains(" -- ")
                        && !l.contains(" as ")
                        && !path.contains(' ')
                        && !segments.is_empty()
                        && (!qualified(alias.unwrap_or(last(path)))
                        && segments.iter().all(|s| tokens.contains(s)))
                        // (an override's hoisted line and the generated one can trim to the
                        // (and what a projection is taken from, 'r' in 'r.f')
                        // a module's name that nothing kept goes through (or a repeated line)
                        // same line: written once)
                        blocked.join(","),
                        continue;
                        continue;
                        continue;
                        e["kind"].as_str().unwrap_or(""),
                        e["message"].as_str().unwrap_or("")
                        if kept.is_empty() {
                        if seen_imports.insert(line.clone()) {
                        late_drops.push(format!("{module}.{name}"));
                        let alias = header.lines().find_map(|l| l.strip_prefix(&brought_as));
                        let brought_as = format!("use {path} as ");
                        let gone = own.and_then(|m| dropped_exports.get(m));
                        let kept: Vec<&str> = (list.iter().copied())
                        let line = Import::Names(path, kept).to_string();
                        let qualifier = alias.unwrap_or(path).trim_end();
                        one_line(&detail),
                        one_line(&first_error),
                        signature_of(name)
                        signature_of(name)
                        signature_of(name)
                        tokens.extend([t, t.split('.').next().unwrap_or(t)]);
                        tsv,
                        tsv,
                        tsv,
                        }
                        }
                    "prune: modules not admitted in full, or declaring nothing, after pruning — {}",
                    "prune: {module} is marked generated and declares {total} thing(s) but has no '-- @generated' block markers — emitted by an older agda2antt? regenerate with port/cubical/regen.sh"
                    )
                    );
                    );
                    );
                    .entry(q.to_string())
                    .or_default()
                    .push(why.to_string());
                    // (after 'use L.M as A' M's names are written 'A.x'; 'use L.M.A' does the same)
                    // (None: an override's line that leads into another library or into 'Prim')
                    admitted.insert(module.clone(), r);
                    bad.join(", ")
                    bad.push(format!("{module} ({} of {total} admitted)", names.len()));
                    blk += 1;
                    changed = true;
                    continue;
                    continue;
                    continue;
                    dropped_total += 1;
                    format!(
                    gone.extend(exported(&name, &block));
                    gone.remove(&e);
                    hole += 1;
                    if !t.is_empty() {
                    if let Import::Module(_, alias) = import
                    if let Import::Names(_, list) = &import
                    if own.is_some_and(|m| removed.contains(m)) {
                    if round > 0 {
                    Import::All(_) => {}
                    Import::Module(..) => found_in = format!("{module}.{}", last(from)),
                    Import::Names(_, names) => gone.retain(|g| names == &[g]),
                    keep.push((name, block));
                    l.starts_with(&format!("{name} :")) || l.starts_with(&format!("{name} {{"))
                    let _ = writeln!(
                    let _ = writeln!(
                    let _ = writeln!(
                    let l = crate::emit::without_marks(l);
                    let own = library.module_at(path);
                    let path = import.path();
                    lost_lines.insert(line.to_string());
                    rej += 1;
                    removed.extend((found_in != *module).then(|| found_in.clone()));
                    removed.remove(module);
                    t.len() > m.len() + 1 && t.starts_with(m) && t.as_bytes()[m.len()] == b'.'
                    {
                    {
                    |(_, header, _): &Kept| header.lines().any(|l| passed_on(l).is_some());
                    || (n.contains(HOLE)
                    || tokens.contains(format!("{m}.{n}").as_str())
                    }
                    }
                    }
                    }
                    }
                "admitted" => adm += 1,
                "prune (round {round}): declarations admitted before pruning are not admitted after it — {} (run 'antt check' on their modules in this half-pruned tree to see why; regenerate from scratch with port/cubical/regen.sh once understood)",
                "prune (round {round}): modules that do not load — {} (run 'antt check' on them in this half-pruned tree; a hand-written module importing a name antt does not admit or a generated module pruning left out, or a trimmed import a module still needs, shows up here; regenerate from scratch with port/cubical/regen.sh once repaired)",
                "skipped" => {
                && !c.contains(' ')
                && *total > 0
                && d != src
                && err.contains("V.M.late"),
                && let Some((_, total)) = admitted.get(module)
                && let Some((c, _)) = rest.split_once(" : ")
                && let Some((q, why)) = rest.split_once(": ")
                && std::fs::read_dir(d)?.next().is_none()
                ("F.antt", &f),
                ("F/Defs.antt", &defs),
                ("F/Defs/R.antt", &r),
                ("F/Defs/S.antt", &s),
                ("T/Deep/Gone.antt", &gone),
                ("T/Deep/GoneToo.antt", &near),
                ("T/L.antt", &lib),
                ("T/M.antt", &other),
                ("T/U.antt", &user),
                ("T/U.antt", &user),
                ("U.antt", &u),
                )
                )
                .and_then(|a| a.first())
                .as_array()
                .as_array()
                .collect();
                .collect::<Vec<_>>()
                .filter_map(|x| x.as_str())
                .find(|l| {
                .flatten()
                .get(module)
                .into());
                .into());
                .into_iter()
                .iter()
                .join(".");
                .lines()
                .map(|(a, _)| a.clone())
                .map(|e| {
                .map(|s| s.to_string_lossy().into_owned())
                .to_string()
                .unwrap_or("")
                .unwrap_or_default();
                .unwrap_or_default();
                _ => {
                _ if let Some(detail) = hole_row(status, why, &first_error) => {
                all_clean = false;
                bad.sort();
                changed = true;
                continue;
                continue;
                continue;
                continue;
                continue; // hand-written: kept whole (and verified at the end)
                dir = d.parent();
                dropped_exports.entry(found_in).or_default().extend(gone);
                for e in exported(name, block) {
                for t in block.split(|c: char| c.is_whitespace() || "(){},;".contains(c)) {
                if adm.contains(&name) {
                if emptied || (matches!(passed, Import::Names(..)) && !gone.is_empty()) {
                if let Some(import) = Import::read(l) {
                if lost_lines.contains(l) {
                if names.len() != *total || empty {
                kept_total += 1;
                late_drops.join(", ")
                let _ = write!(out, "{}{name}\n{block}", crate::emit::MARKER);
                let _ = writeln!(md, "| {module} | (no report: {e}) | | | | |");
                let emptied = texts.get(from).is_none_or(|(_, _, keep)| keep.is_empty());
                let empty = *total == 0 && !texts.get(module).is_some_and(passes_on);
                let l = line.trim_end();
                let mut found_in = module.clone();
                let mut gone = dropped_exports.get(from).cloned().unwrap_or_default();
                let passes_on =
                let segments: Vec<&str> = n.split(HOLE).filter(|s| !s.is_empty()).collect();
                let Some(from) = library.module_at(passed.path()) else {
                let Some(passed) = passed_on(line) else {
                match &passed {
                names.insert("late".to_string());
                names.insert(name.clone());
                None => unloadable.push(module.clone()),
                out.push(c.to_string());
                out.push_str(line);
                reasons
                return Err(format!(
                return Err(format!(
                Some(r) => {
                std::fs::remove_dir(d)?;
                tokens.contains(n)
                tokens.iter().any(|t| {
                unloadable.join(", ")
                }
                }
                }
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
                })
                })
                })
                };
                };
            "-- {module}: generated by tools/agda2antt (test)
            "a binder that is irrelevant".to_string(),
            "a level".to_string(),
            "a longer module name is not a match"
            "a qualified use keeps the alias's line: {u}"
            "agda2antt-prune-{tag}-{}-{:?}",
            "alias",
            "empty",
            "empty2",
            "from l.F use R, a, b",
            "from l.F.Defs use *",
            "from l.F.Defs.R use R",
            "imports",
            "passes",
            "{e_after}"
            "{err}"
            "{f_after}"
            "{}use l.T.D as T⋅D
            "{}use l.T.D as T⋅D
            "{}use l.T.D.{{D1, c}}\n\n{m}e1\npub e1 : D1\ne1 = c\n",
            "{}use l.T.Deep.Gone.{{g}}\nuse l.T.Deep.GoneToo.{{ab}}\nuse l.T.Deep.Gone as G\n\n{m}u\nu : Type 1\nu = ab\n",
            "{}use l.T.L as T⋅L\nuse l.T.L.{{D, c, ◌∙◌, extra}}\nuse l.T.L.{{ -◌, extra}}\nuse l.T.M as T⋅M\n\n{m}u\nu : D\nu = (c ∙ T⋅L.q (- c))\n\n{m}h\nh : D\nh = ? (extra T⋅M.w)\n",
            "{}{m}ab\nab : Type 1\nab = Type 0\n",
            "{}{m}D1\npub data D1 : Type 0 where\n  c : D1\n\n{m}D2\npub data D2 : Type 0 where\n  c : ? → D2\n\n",
            "{}{m}D\npub data D : Type 0 where\n  c : D\n\n{m}◌∙◌\n◌∙◌ : D → D → D\n◌∙◌ x y = x\n\n{m}extra\nextra : D → D\nextra x = x\n\n{m}q\nq : D → D\nq x = x\n",
            "{}{m}h\nh : ?\n\n{m}late\nlate : Type 1\nlate = Type 0\n",
            "{}{m}keep
            && let Some(n) = d["name"].as_str()
            &[
            &[
            &[
            &[("T/D.antt", &d), ("T/E.antt", &e), ("T/F.antt", &f)],
            &[("X/Y/Z.antt", &format!("{}{m}z\nz : ?\n", header("X.Y.Z")))],
            )
            )
            .any(|l| Import::read(l).is_some() && l.contains(" c"));
            .collect();
            .filter(|(_, (_, _, keep))| keep.is_empty())
            .into());
            .into());
            .is_some_and(|l| l.starts_with(&format!("-- {module}: generated by tools/agda2antt")))
            .iter()
            .lines()
            .map(|(module, _)| module.clone())
            .next()
            // (a file that holds 'mod' lines alone declares nothing: it is the tree's, tree.rs)
            // a name is trimmed from importers only if NO surviving block of this module still
            // admitted in the next round, which is the late-drop error above.
            // and the directories that held only it, up to src/
            // exactly that — a group keeps the names some kept block spells (bare,
            // exports that spelling (constructors overload by spelling: two truncated HITs in one
            // module both export 'hub' and 'spoke')
            // qualified, or for a mixfix name its segments), and a module's alias stays while
            // some kept block refers to the module qualified. A name
            // the claim, checked: every module admitted in full
            // this drops wrongly cannot go unnoticed: the block that needed it stops being
            // what the surviving blocks still mention, as tokens: a 'use' line survives for
            ],
            ],
            ],
            all_clean = false;
            changed = true;
            continue;
            dropped_exports.insert(module.clone(), gone);
            e_after.contains("use l.T.D as T⋅D\nfrom l.T.D use keep\n"),
            eprintln!("agda2antt: prune: {module} has no admitted declaration — module left out");
            Err(e) => {
            err.contains("admitted before pruning are not admitted after it")
            f_after.contains("use l.T.D as T⋅D\n") && !f_after.contains("lose"),
            for (_, block) in keep {
            for (module, (names, total)) in &admitted {
            for (name, block) in &keep {
            for (name, block) in bs {
            for (name, block) in keep {
            for line in header.lines() {
            for line in header.split_inclusive('\n') {
            format!("unfoldable pub {all}\npub use l.F.Defs.R\npub {record}\npub use l.F.Defs.S\n");
            header("T.D")
            header("T.D")
            header("T.Deep.GoneToo")
            header("T.E")
            header("T.E")
            header("T.F")
            header("T.L")
            header("T.U")
            header("T.U")
            header("V.M")
            header.push_str(line);
            hole_row("has-holes", Some(&why), "").as_deref(),
            hole_row("rejected", Some(&why), "CannotInfer: write the type").as_deref(),
            if !bad.is_empty() {
            if !block.contains('?') && (!uses_c || imports_c) {
            if !is_generated(module, &text) {
            if bs.is_empty()
            if bs.len() == 2 {
            if crate::tree::only_mod_lines(&std::fs::read_to_string(&p)?) {
            if let Some(rest) = line.strip_prefix("  ")
            if let Some(rest) = line.trim_start().strip_prefix("hole in ")
            if out != *header {
            if removed.contains(module) {
            in_data = false;
            in_data = true;
            last.1.push_str(line);
            let (_, bs) = blocks(&t);
            let (header, bs) = blocks(&text);
            let _ = std::fs::remove_file(residue.join(format!("{module}.tsv")));
            let adm = admitted
            let blocked: Vec<&str> = d["depends_on_unadmitted"]
            let first_error = d["errors"]
            let mentioned = |m: &str, n: &str| {
            let mut bad = Vec::new();
            let mut dir = path.parent();
            let mut gone = HashSet::new();
            let mut keep = Vec::new();
            let mut names = HashSet::new();
            let mut out = String::new();
            let mut seen_imports: HashSet<String> = HashSet::new();
            let mut tokens: HashSet<&str> = HashSet::new();
            let name = d["name"].as_str().unwrap_or("?");
            let name = rel
            let one_line = |s: &str| s.replace(['\n', '\t'], " ");
            let p = root.join("src").join(rel);
            let qualified = |m: &str| {
            let rel = p.strip_prefix(src)?.with_extension("");
            let status = d["status"].as_str().unwrap_or("?");
            let t = std::fs::read_to_string(p)?;
            let text = std::fs::read_to_string(path)?;
            let uses_c = block.lines().any(|l| l.ends_with("= c"));
            let why = reasons.get(&format!("{module}.{name}"));
            match report(path)? {
            match status {
            module_text
            modules_under(src, &p, out)?;
            n += 1;
            names.insert(n.to_string());
            Ok(Some((names, bs.len())))
            Ok(v) => v,
            out.push((name, p));
            out.push((name.trim().to_string(), String::new()));
            removed_total += 1;
            return Err(format!(
            return Err(format!(
            return Ok((kept_total, dropped_total, removed_total));
            root.join("src/T/Deep/GoneToo.antt").exists(),
            Some("a binder that is irrelevant; a level (antt: CannotInfer: write the type)")
            Some("a binder that is irrelevant; a level")
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::remove_file(path)?;
            std::fs::write(p, text).unwrap();
            std::fs::write(path, out)?;
            std::fs::write(residue.join(format!("{module}.tsv")), tsv)?;
            std::process::id(),
            std::thread::current().id()
            texts.insert(module.clone(), (path.clone(), header, keep));
            u.contains("use l.T.L as T⋅L\n"),
            while let Some(d) = dir
            {
            {
            {
            {
            |_: &Path| -> R<Admitted> { Ok(Some((HashSet::from(["old".to_string()]), 1))) };
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
        "# Residue of the generated cubical library\n\nWritten by 'agda2antt residue' from antt's own report on each module. admitted = checked by the kernel; rejected = antt refused the declaration itself; holes = the translator left a '?'; blocked = rejected only because something it uses was not admitted. Each module's rows are in residue/<Module>.tsv.\n\n| module | declarations | admitted | rejected | holes | blocked |\n|---|---|---|---|---|---|\n",
        "agda2antt: residue: {t_decl} declarations, {t_adm} admitted, {t_rej} rejected, {t_hole} holes, {t_blk} blocked -> {}",
        "has-holes" => Some(reasons.unwrap_or_default()),
        "rejected" => reasons.map(|r| format!("{r} (antt: {first_error})")),
        "| **total** | {t_decl} | {t_adm} | {t_rej} | {t_hole} | {t_blk} |"
        && let Ok(text) = std::fs::read_to_string(p)
        )
        ));
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        // 'late' is admitted only while the file still has two blocks: dropping 'h' un-admits it,
        // 'user' keeps u (mentions D, c bare, ◌∙◌ only infix through its segment, T⋅L.q
        // (its dropped declarations, if it had any, are rows in the residue): an empty module
        // (the variables are spelled like what goes)
        // a directory emptied by the removal goes; src/ itself and non-empty ones stay
        // a generated module none of whose declarations survives is left out of the tree
        // drop blocks; collect each generated module's DROPPED exports
        // every drop happens in round 0: a declaration admitted there and not admitted after
        // in the residue, so stop and let someone look rather than commit the loss silently
        // kept can refer to it), and a plain list of M's names loses those that M dropped
        // lost a name to the import trimming — either way it would leave the tree without a row
        // nothing of the group is left, and the module is still written qualified
        // only h needed (T.M's)
        // per generated module: its file, header text, and the blocks kept
        // pruning was admitted on the strength of something antt did not admit (antt enters a
        // qualified) and loses h (a hole) together with the name only h mentioned (extra —
        // record or data type whose companion definitions it refused, so its users check) or
        // rewrite the other generated modules: a 'use' of a module left out goes (nothing
        // says nothing, and the port gate rightly refuses one
        // still exported by T.L, so only the mention check can drop it) and the alias
        // the fake counts blocks, so hand it an oracle that sees the declaration antt would see
        // the tree of 'mod' lines follows: the module that went has no line
        // What a module passes on from below: a line goes with what it names, and a module stays for a line that stays.
        // what antt admits now, per module (and how many declarations it saw)
        // What went below is also gone under the path by which other files name it.
        // which antt never does — so prune must stop rather than drop it silently
        ];
        _ => None,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!gone.iter().any(|it| u.contains(it)), "{u}");
        assert!(!root.join("src/T/Deep/Gone.antt").exists());
        assert!(!u.contains("extra"), "{u}");
        assert!(!u.contains("use l.T.M"), "{u}");
        assert!(d_after.contains("data D1") && !d_after.contains("data D2"));
        assert!(e_after.contains("e1 = c"));
        assert!(e_after.contains("e2 = T⋅D.far"), "{e_after}");
        assert!(e_after.contains("from l.T.D use D1, c"), "{e_after}");
        assert!(err.contains("no '-- @generated' block markers"), "{err}");
        assert!(only.join("src").is_dir() && !only.join("src/X").exists());
        assert!(read("F.antt").contains(&kept), "{}", read("F.antt"));
        assert!(root.join("src/U/Old.antt").exists());
        assert!(u.contains("from l.F use a\nuse l.F.R\n\n"), "{u}");
        assert!(u.contains("from l.T.Deep.GoneToo use ab"), "{u}");
        assert!(u.contains("from l.T.L use -◌\n"), "{u}");
        assert!(u.contains("from l.T.L use D, c, ◌∙◌\n"), "{u}");
        assert_eq!(
        assert_eq!(
        assert_eq!((kept, dropped, removed), (2, 1, 0));
        assert_eq!((kept, dropped, removed), (2, 1, 1));
        assert_eq!((kept, dropped, removed), (6, 1, 0));
        assert_eq!(deep, "pub mod GoneToo\n");
        assert_eq!(hole_row("has-holes", None, "").as_deref(), Some(""));
        assert_eq!(hole_row("rejected", None, "TypeMismatch: …"), None);
        assert_eq!(hole_row("skipped", Some(&why), ""), None);
        assert_eq!(prune_with(&only, fake).unwrap(), (0, 1, 1));
        assert_eq!(prune_with(&root, fake).unwrap(), (3, 4, 1));
        crate::tree::lay(&src)?;
        Err(_) => return Ok(None),
        for (module, (_, header, _)) in &texts {
        for (module, (path, ..)) in texts.iter().filter(|(m, _)| removed.contains(*m)) {
        for (module, (path, header, keep)) in &texts {
        for (module, path) in &modules {
        for (module, path) in &modules {
        for (name, block) in &bs {
        for (rel, text) in files {
        for d in v["declarations"].as_array().into_iter().flatten() {
        for line in text.lines() {
        format!(
        if !changed {
        if !late_drops.is_empty() {
        if !unloadable.is_empty() {
        if adm != n {
        if d["status"].as_str() == Some("admitted")
        if in_data {
        if let Some(name) = line.strip_prefix(marker) {
        if line.starts_with("pub data ") {
        if p.is_dir() {
        let (_, bs) = blocks(&text);
        let (kept, dropped, removed) = prune_with(&root, fake).unwrap();
        let (kept, dropped, removed) = prune_with(&root, fake).unwrap();
        let (kept, dropped, removed) = prune_with(&root, fake).unwrap();
        let (mut n, mut adm, mut rej, mut hole, mut blk) = (0, 0, 0, 0, 0);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(only);
        let _ = std::fs::remove_dir_all(root);
        let _ = std::fs::remove_dir_all(root);
        let _ = std::fs::remove_dir_all(root);
        let _ = std::fs::remove_dir_all(root);
        let _ = std::fs::remove_dir_all(root);
        let _ = std::fs::remove_dir_all(root);
        let _ = std::fs::remove_dir_all(root);
        let _ = writeln!(md, "| {module} | {n} | {adm} | {rej} | {hole} | {blk} |");
        let d = format!(
        let d = format!(
        let d_after = std::fs::read_to_string(root.join("src/T/D.antt")).unwrap();
        let deep = std::fs::read_to_string(root.join("src/T/Deep.antt")).unwrap();
        let defs = file("F.Defs", format!("{m}a\na : T\n\n{m}b\nb : ?\n"));
        let e = format!(
        let e = format!(
        let e_after = std::fs::read_to_string(root.join("src/T/E.antt")).unwrap();
        let e_after = std::fs::read_to_string(root.join("src/T/E.antt")).unwrap();
        let err = prune_with(&root, fickle).unwrap_err().to_string();
        let err = prune_with(&root, sees_one).unwrap_err().to_string();
        let f = file("F", format!("{passes}mod Defs\n\n{m}f\nf : ?\n"));
        let f = format!(
        let f_after = std::fs::read_to_string(root.join("src/T/F.antt")).unwrap();
        let fickle = |p: &Path| -> R<Admitted> {
        let file = |module: &str, rest: String| format!("{}{rest}", header(module));
        let gone = ["Gone.{", "Gone use", "as G"];
        let gone = format!("{}{m}g\ng : ?\n", header("T.Deep.Gone"));
        let imports_c = text
        let kept = format!("unfoldable pub {all}\npub use l.F.Defs.R\nmod Defs\n");
        let lib = format!(
        let lines = format!("{list}\nuse l.F.R\nuse l.F.S\n");
        let m = crate::emit::MARKER;
        let m = crate::emit::MARKER;
        let m = crate::emit::MARKER;
        let m = crate::emit::MARKER;
        let m = crate::emit::MARKER;
        let m = crate::emit::MARKER;
        let module_text = std::fs::read_to_string(path).unwrap_or_default();
        let mut admitted: HashMap<String, (HashSet<String>, usize)> = HashMap::new();
        let mut changed = false;
        let mut dropped_exports: HashMap<String, HashSet<String>> = HashMap::new();
        let mut kept_total = 0;
        let mut late_drops: Vec<String> = Vec::new();
        let mut lost_lines: HashSet<String> = HashSet::new();
        let mut modules = Vec::new();
        let mut names = HashSet::new();
        let mut removed: HashSet<String> = texts
        let mut texts: HashMap<String, Kept> = HashMap::new();
        let mut tsv = String::from("declaration\tstatus\tdetail\tgenerated signature\n");
        let mut unloadable = Vec::new();
        let near = format!(
        let old = format!("{}old : Type 1\nold = Type 0\n", header("U.Old"));
        let only = tree(
        let other = format!("{}{m}w\nw : Type 1\nw = Type 0\n", header("T.M"));
        let out = Command::new(antt).arg("report").arg(path).output()?;
        let p = e.path();
        let passes =
        let project = r#"{"name": "l"}"#;
        let r = file("F.Defs.R", format!("{m}R\nR : ?\n\n{m}r\nr : T\n"));
        let read = |at: &str| std::fs::read_to_string(root.join("src").join(at)).unwrap();
        let root = std::env::temp_dir().join(format!(
        let root = tree(
        let root = tree(
        let root = tree(
        let root = tree(
        let root = tree("late", &[("V/M.antt", &text)]);
        let root = tree("overload", &[("T/D.antt", &d), ("T/E.antt", &e)]);
        let root = tree("unmarked", &[("U/Old.antt", &old)]);
        let s = file("F.Defs.S", format!("{m}s\ns : ?\n"));
        let sees_one =
        let signature_of = |name: &str| -> String {
        let text = format!(
        let text = std::fs::read_to_string(path)?;
        let text = String::from_utf8_lossy(&out.stdout);
        let u = file("U", format!("{lines}\n{m}u\nu = λ b S R. a R.r S.0\n"));
        let u = read("U.antt");
        let u = std::fs::read_to_string(root.join("src/T/U.antt")).unwrap();
        let u = std::fs::read_to_string(root.join("src/T/U.antt")).unwrap();
        let user = format!(
        let user = format!(
        let v: serde_json::Value = match serde_json::from_str(&text) {
        let why = vec![
        md,
        modules_under(&src, &src, &mut modules)?;
        Ok(Some((names, bs.len())))
        Ok(v) => v,
        passes_on(
        passes_on("use l.F.Defs.*", "use l.F.Defs.R.{R}", "use l.F.{R, a, b}");
        prune_with(&root, fake).unwrap();
        residue.display()
        return Ok(None);
        root
        std::collections::HashMap::new();
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("antt-project.json"), project).unwrap();
        t_adm += adm;
        t_blk += blk;
        t_decl += n;
        t_hole += hole;
        t_rej += rej;
        text.lines()
        total += 1;
        type Kept = (PathBuf, String, Vec<(String, String)>);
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
        } else if let Some(last) = out.last_mut() {
        } else if p.extension().is_some_and(|x| x == "antt") {
        } else {
        } else {
        };
        };
        };
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (header, out)
    );
    );
    );
    // local name, the same key antt's report gives) under "Module: …" headers
    // the emitter's header, first line: "-- <Module>: generated by tools/agda2antt from …"
    // the emitter's hole reasons: lines "  hole in Module.local: reason" (the antt module and
    /// A fake of antt's report, textual: a block is admitted unless its text has a '?' or uses
    /// A module that is brought in under its alias as well: its group loses what the exporter
    /// A throwaway tree root: a project file that names the library 'l', and 'files' under src/.
    /// dropped, a qualified use is looked for under the ALIAS, and the alias's line stays.
    /// the constructor 'c' without a 'use' line that still lists 'c'.
    antt: &Path,
    entries.sort_by_key(|e| e.path());
    eprintln!(
    Err("prune: the tree did not stabilize in four rounds (port/cubical/regen.sh regenerates it from scratch)".into())
    fn a_declaration_rejected_for_the_translator_s_hole_is_a_hole_with_its_reason() {
    fn a_declaration_that_stops_being_admitted_after_round_0_is_an_error() {
    fn a_generated_file_without_block_markers_is_an_error_not_a_deletion() {
    fn a_module_with_nothing_left_goes_with_its_imports_and_directories() {
    fn a_name_still_exported_by_a_kept_block_stays_in_importers() {
    fn fake(path: &Path) -> R<Admitted> {
    fn header(module: &str) -> String {
    fn imports_are_recomputed_from_what_the_kept_blocks_mention() {
    fn passes_on(all: &str, record: &str, list: &str) {
    fn the_group_of_a_module_that_has_its_alias_is_trimmed_like_any_other() {
    fn tree(tag: &str, files: &[(&str, &str)]) -> PathBuf {
    fn what_a_module_passes_on_goes_with_what_it_names() {
    for (module, path) in &modules {
    for d in v["declarations"].as_array().into_iter().flatten() {
    for e in entries {
    for line in block.lines() {
    for line in text.split_inclusive('\n') {
    for round in 0..4 {
    if !v["stopped"].is_null() {
    if let Some(p) = summary_txt
    Import::read(line.strip_prefix("pub ")?)
    let (mut t_decl, mut t_adm, mut t_rej, mut t_hole, mut t_blk) = (0, 0, 0, 0, 0);
    let _ = writeln!(
    let is_generated = |module: &str, text: &str| {
    let library = crate::antt_library::AnttLibrary::at(&src)?;
    let line = line.strip_prefix("unfoldable ").unwrap_or(line);
    let marker = crate::emit::MARKER;
    let mut all_clean = true;
    let mut dropped_total = 0;
    let mut entries: Vec<_> = std::fs::read_dir(dir)?.flatten().collect();
    let mut header = String::new();
    let mut in_data = false;
    let mut md = String::from(
    let mut modules = Vec::new();
    let mut names = std::collections::HashSet::new();
    let mut out = vec![name.to_string()];
    let mut out: Vec<(String, String)> = Vec::new();
    let mut reasons: std::collections::HashMap<String, Vec<String>> =
    let mut removed_total = 0;
    let mut total = 0;
    let out = Command::new(antt).arg("report").arg(path).output()?;
    let reasons = why.map(|w| w.join("; "));
    let residue = residue.to_path_buf();
    let src = root.join("src");
    let src = root.join("src");
    let text = String::from_utf8_lossy(&out.stdout);
    let v: serde_json::Value = match serde_json::from_str(&text) {
    match status {
    modules_under(&src, &src, &mut modules)?;
    Ok(())
    Ok(all_clean)
    Ok(Some((names, total)))
    out
    path: &Path,
    prune_with(root, |path| admitted_names(antt, path))
    std::fs::create_dir_all(&residue)?;
    std::fs::write(residue.join("SUMMARY.md"), md)?;
    use std::collections::HashSet;
    use std::collections::{HashMap, HashSet};
    use super::*;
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
    };
    };
"
",
",
",
#[cfg(test)]
) -> R<Option<(std::collections::HashSet<String>, usize)>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! 'agda2antt prune': rewrite every generated module keeping only the declaration blocks antt
//! 'agda2antt residue': run 'antt report' over every generated module and write the
//! admitted (each block opens with the emitter's marker line), trimming the lists of names from a module M
//! and residue/SUMMARY.md (counts per module) — into the directory given (the work directory:
//! loads; what was dropped is exactly the residue.
//! repairer's worklist — residue/<Module>.tsv (one row per declaration antt did not admit)
//! so that every committed module is admitted in full, declares something or passes it on, and the tree still
//! the residue is not committed).
//! to the names that survive in M and leaving out a module with nothing left in it,
/// 'prune' over any oracle for "which declarations of this module file are admitted, and how
/// 'pub data D … where' on one line, then one constructor per line as two spaces, the name, ' : ').
/// 'root' is the tree holding antt-project.json; 'antt' the checker binary; 'hole_notes' the
/// 'use' of it in the generated modules, and the 'mod' lines are written anew (tree.rs); repeat until a round changes nothing, then verify that
/// a block DROPPED from M and by no block KEPT in M — constructors overload by spelling — so a
/// a generated module left with no declaration at all is removed from the tree, with every
/// A generated module split at the emitter's marker lines: (header, [(name, block)]).
/// A miss can only make pruning louder, never lose work silently: on a dropped block it leaves a
/// be trimmed, which un-admits the importer in the next round (→ the late-drop error).
/// belongs in round 0: a module that stops loading, or a declaration that stops being admitted,
/// blocks kept and dropped and of modules removed.
/// constructors — read off the text the emitter writes (decl.rs data_decl / trunc.rs: the head
/// data type whose companion definitions it refused), and is an error (the tree is then
/// declaration. (To antt one with a hole for a type has holes. It can be "rejected" all the same, for what
/// emitter's own reasons per (module, declaration), from emit-summary.txt when available.
/// every module — hand-written ones included — loads, declares something or passes it on, and is admitted in
/// full. antt admits a declaration only when everything it uses is admitted, so every drop
/// header accordingly (a name is removed from a list of M's names iff it was exported by
/// in a later round means the rewriting lost something (or antt admitted a user of a record or
/// Keep only admitted declaration blocks in every generated module under root/src and trim the
/// left half-pruned; regen.sh regenerates it from scratch). Returns the number of generated
/// many it declares" (None: the module does not load) — antt's report in production, a fake in
/// mis-parsed export can only leave a stale name, which antt reports loudly, never delete work);
/// other: the translator's reasons 'why', and after them antt's first error if antt rejected the
/// readable — the module did not load).
/// stale import name (the importer stops loading → error); on a kept block it lets a live spelling
/// The admitted declaration names of a module, from 'antt report' (None if the report is not
/// The detail of the table's row for a declaration in which the translator left a '?', None for any
/// the hole takes away: a pattern at an argument whose type is the hole, say. By itself such a message would have the reader mend what
/// The names a block exports: its declaration's name and, for a data declaration, its
/// the tests below.
/// the translator left out.)
/// What a line of a header passes on, if it is marked 'pub'.
e1 : Type 1
e1 = keep
e2 : Type 1
e2 = T⋅D.far
f1 : Type 1
f1 = T⋅D.far
far : Type 1
far = Type 0
fn admitted_names(
fn blocks(text: &str) -> (String, Vec<(String, String)>) {
fn exported(name: &str, block: &str) -> Vec<String> {
fn hole_row(status: &str, why: Option<&Vec<String>>, first_error: &str) -> Option<String> {
fn modules_under(src: &Path, dir: &Path, out: &mut Vec<(String, PathBuf)>) -> R<()> {
fn prune_with(root: &Path, report: impl Fn(&Path) -> R<Admitted>) -> R<(usize, usize, usize)> {
keep : Type 1
keep = Type 0
lose : ?
mod tests {
pub fn passed_on(line: &str) -> Option<Import<'_>> {
pub fn prune(root: &Path, antt: &Path) -> R<(usize, usize, usize)> {
pub fn run(root: &Path, antt: &Path, summary_txt: Option<&Path>, residue: &Path) -> R<bool> {
type Admitted = Option<(std::collections::HashSet<String>, usize)>;
type R<T> = Result<T, Box<dyn std::error::Error>>;
use crate::antt_library::Import;
use crate::names::{HOLE, last};
use l.T.D.{{keep, lose}}
use l.T.D.{{lose}}
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
{m}e1
{m}e2
{m}f1
{m}far
{m}lose
}
}
}
}
}
}
}
}
}
}
