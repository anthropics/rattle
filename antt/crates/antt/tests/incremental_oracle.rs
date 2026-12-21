





















































































































































                                        Some((tb.open, tb.close))
                                    "{tag}module {key} does not stand as judged ({}), with nothing edited since the run before; a run from nothing gives it a checked file, and no module that is made again reaches it",
                                    "{tag}module {key} does not stand as judged ({}), with nothing edited since the run before; its checked file states no refusal, and no module that is made again reaches it",
                                    "{}{}{}",
                                    &p.src[a1..b1]
                                    &p.src[a2..b2],
                                    &p.src[b1..a2],
                                    // (the pun's own token may be in the resolution table: this rewrite wins)
                                    _ => None,
                                    antt_elab::cst::Binder::Implicit(tb) => {
                                    format!("({inner})"),
                                    if p.src[p.end(*open)..p.start(*close)].trim() == old =>
                                    let (ps, pe) = (p.end(*open), p.start(*close));
                                    m.origin.words()
                                    m.origin.words()
                                    named.contains(&i.as_str()) || !own.contains(&i.as_str())
                                    p.end(close),
                                    p.start(open),
                                    site,
                                    sites.push((p.start(*label), p.end(*label), new.clone()));
                                    sites.push((ps, pe, format!("{new} = {old}")));
                                    sites.retain(|(s, e, _)| *e <= ps || *s >= pe);
                                    }
                                "ORDER-ORACLE {tag}{swapped} of {pairs} pairs of modules changed order; {} cache files compared",
                                "record {} / {} ↔ {}",
                                && (usual.imports.get(m).into_iter().flatten()).all(|i| {
                                && p.src[a1..b1] != p.src[a2..b2]
                                &p.src[ta..tb],
                                (d.name.clone(), d.kind, d.span, at)
                                (self.ws.reach(path).iter()).any(|above| made.contains(above))
                                (self.ws.reach(path).iter()).any(|above| made.contains(above))
                                ));
                                ));
                                ));
                                );
                                .filter(|n| usual_files.get(**n) != other_files.get(**n))
                                .is_some_and(lets_its_module_stand)
                                .is_some_and(lets_its_module_stand)
                                .is_some_and(|(_, name)| name.starts_with(&below))
                                .map(|n| format!("{tag}the cache's file {n} differs, or one run lacks it")),
                                _ => None,
                                _ => None,
                                _ => {}
                                a1,
                                alias,
                                at = *cod;
                                at = *cod;
                                b2,
                                c.messages.push(format!(
                                c.messages.push(format!(
                                ConDecl::Con { names, .. } if names.len() == 1 => Some(names[0]),
                                continue;
                                continue;
                                continue;
                                doms.push(p.expr_range(*dom));
                                FieldDecl::Field { name, .. } => Some(*name),
                                format!("{dname} / {} ↔ {}", p.text(n1), p.text(n2)),
                                implicit = implicit.or(binders.iter().find_map(|b| match b {
                                Item::Levels { open, close, .. }
                                Item::NamedArg { name: label, .. } if p.text(*label) == old => {
                                let at: Vec<_> = d.noted.iter().map(|n| (n.at, n.kind)).collect();
                                let inner = &p.src[p.end(open)..p.start(close)];
                                let text = format!(
                                names.len()
                                names[0],
                                out.push(mk(
                                out.push(mk(a, a, format!("{} → ", &p.src[a..b]), site));
                                out.push(mk(a1, b2, text, site));
                                p.line_end(tb),
                                p.line_start(p.start(names[0])),
                                p.text(n1),
                                p.text(n2)
                                p.text(rd.name),
                                panic!("ANTT_ORACLE_KINDS: bad repetition in `{w}`")
                                path,
                                syntax: None,
                                text,
                                {
                                | Item::InstancePun { open, close, .. }
                                }
                                }
                                })
                                }));
                            !named.contains(*m)
                            "abbrev ".into(),
                            "{tag}module {key} does not stand above the edited module, yet its fresh report or its kernel items moved with the edit"
                            "{tag}module {key} does not stand above the edited module, yet the run over the whole directory made it again ({})",
                            "{tag}module {key} was asked for and is not reported"
                            "{tag}module {key} was LOADED warm with notes that are not the fresh run's:\nfresh: {:?}\nwarm:  {:?}",
                            && matches!(mark, Mark::Instance | Mark::Pattern) =>
                            (f.key.split_once(':'))
                            (fresh.get(key).and_then(|f| f.artifact.as_deref()))
                            (fresh.get(key).and_then(|f| f.artifact.as_deref()))
                            (m.path.as_ref()).is_some_and(|path| {
                            (m.path.as_ref()).is_some_and(|path| {
                            (names.iter())
                            (range(i - 1).1, range(i).1)
                            (range(i).0, range(i + 1).0)
                            ))
                            ));
                            ),
                            ),
                            *name,
                            ..
                            ..
                            .collect(),
                            .collect(),
                            .collect();
                            .collect();
                            .collect();
                            .collect();
                            .collect::<Vec<_>>()
                            .collect::<Vec<_>>()
                            .filter(|m| !m.origin.loaded())
                            .filter(|m| !m.origin.loaded())
                            .filter_map(|c| match c {
                            .filter_map(|f| match f {
                            .filter_map(|m| m.path.as_deref())
                            .filter_map(|m| m.path.as_deref())
                            .into_iter()
                            .iter()
                            .join("\n")
                            .map(|(i, _)| g.start + i)
                            .map(|d| {
                            .map(|item| (item.name, item.alias.map(|(_, b)| b)))
                            .match_indices('\n')
                            .strip_suffix(": fresh only")?
                            .take(12)
                            .to_string(),
                            _ => break,
                            _ => None,
                            _ => None,
                            _ => None,
                            _ => None,
                            a1,
                            a1,
                            a1,
                            a1,
                            antt_terms::StackBudget::at_thread_entry(antt_terms::STACK_BYTES);
                            b.forced = Some((edit, test));
                            b.forced = Some((edit.clone(), TEST));
                            b.scenario(&[broken, kind], i);
                            b.scenario(&[kind], i);
                            b.then_drawn = Some(in_the_same_file);
                            b2,
                            b2,
                            b2,
                            b2,
                            ConDecl::Fixity(f) => Some(f),
                            continue;
                            continue;
                            ctx,
                            ctx,
                            end,
                            end,
                            endo.push((t, p.text(names[0])));
                            Expr::Arrow { dom, .. } => Some((names[0], p.expr_range(*dom))),
                            Expr::Arrow { dom, cod, .. } => {
                            Expr::Pi { binders, cod, .. } => {
                            f.noted, w.noted
                            f.resolutions(file, Some(cache), stack);
                            FieldDecl::Fixity(f) => Some(f),
                            format!(
                            format!(
                            format!("data {} / {} ↔ {}", p.text(dd.name), p.text(n1), p.text(n2)),
                            format!("ruleset {set} / {} ↔ {}", text(i), text(i + 1)),
                            format!("{} ↔ {} (bodies)", p.text(x.name), p.text(y.name)),
                            format!("{}{}{}", &p.src[a2..b2], &p.src[b1..a2], &p.src[a1..b1]),
                            format!("{}{}{}", &p.src[a2..b2], &p.src[b1..a2], &p.src[a1..b1]);
                            format!("{}{}{}", &p.src[a2..b2], &p.src[b1..a2], &p.src[a1..b1]);
                            format!("{}{}{}", text(i + 1), &p.src[b1..a2], text(i)),
                            g.end = end;
                            g.end = end;
                            head: d,
                            head: d,
                            if !edit.file.ends_with(&file) {
                            if can_stand(key) && !kept_below && !over_a_stop(m) {
                            if can_stand(key) && !kept_below && !over_a_stop(m) {
                            if let [(a1, b1), (a2, b2), ..] = doms[..]
                            if let Some(&(a, b)) = doms.first() {
                            if let Some((open, close)) = implicit {
                            if p.line_of(names[0]) != p.line_of(dd.cons.kw) =>
                            if serial % threads != shard {
                            if serial % threads != shard {
                            ks,
                            let (ta, tb) = p.expr_range(*ty);
                            let c = p.fresh("con'oracle");
                            let kept_below = m.origin.loaded() && reached_by_one_that_is_made(m);
                            let kept_below = m.origin.loaded() && reached_by_one_that_is_made(m);
                            let line = format!("{}{c} : {ty}\n", p.indent_of(first));
                            let nl = ends[rng.below(ends.len())];
                            let site = text.lines().next().unwrap_or("").to_string();
                            let text = format!("{}{}", &p.src[a2..b2], &p.src[a1..b1]);
                            local(i) == local(j) && p.text(items[i].0) != p.text(items[j].0)
                            m.own && m.stands && matches!(m.origin, Origin::LoadedInPart { .. })
                            match it {
                            name,
                            name,
                            None => format!("← {}", text(i)),
                            None => lines,
                            opened: None,
                            opened: None,
                            out.push(mk(
                            out.push(mk(end, end, line, dname));
                            out.push(mk(nl, nl, " -- (oracle) trailing".into(), name));
                            out.push(mk(start, at, text, site));
                            p.head_name(g.head),
                            p.head_name(g.head),
                            p.line_end(p.expr_range(*ty).1),
                            p.line_start(p.start(public.unwrap_or(*name))),
                            p.start(*kw),
                            p.start(a),
                            p.start(a),
                            p.start(a),
                            public,
                            public,
                            r.trim().parse::<usize>().unwrap_or_else(|_| {
                            serial += 1;
                            serial += 1;
                            Some((
                            Some((public.unwrap_or(*name), *ty))
                            Some(rest) => rest.trim_start().to_string(),
                            Some(s) => format!("{lines} / {s}"),
                            start,
                            start,
                            String::new(),
                            swapped,
                            text,
                            text,
                            ty,
                            ty,
                            unasked[key].origin.words()
                            UseTree::Leaf {
                            usual_files.keys().chain(other_files.keys()).collect();
                            walk(p, &b.items, Ctx::Where, out);
                            {
                            | Decl::Bundle { .. }
                            | Decl::Data(_)
                            | Decl::Record(_)
                            | Decl::Ruleset { .. }
                            || (kind == "body" && name.ends_with(".@unfolding"))
                            }
                            }
                            }
                            }
                            }
                            }
                            }
                            }
                            }
                            }
                            }
                            } => Some((*path, alias.map(|(_, a)| a))),
                            })
                            })
                            })
                            })
                            })
                            }),
                        !reference[&f.key].accepted,
                        !reference[&f.key].accepted,
                        "abbrev pub x : Type 1\nx = Type 0\n".to_string(),
                        "edits behind a broken proof, thread {} of {threads}",
                        "Other.antt",
                        "{indent}mod _ (x{f} : Type 0) where\n{indent}  {f} : Type 1\n{indent}  {f} = Type 0\n\n"
                        "{rerun}\n  - no site for a {} edit anywhere in the tree",
                        "{tag}module {key} ({} fresh, {} warm): the artifact bytes differ — {}",
                        "{tag}module {key} ({} fresh, {} warm): the reports differ:\n{}",
                        "{tag}module {key} has come with the edit: no kind of edit is to make a module come or go"
                        "{tag}module {key} is gone with the edit: no kind of edit is to make a module come or go"
                        "{tag}module {key} is reported, and the fresh run over the whole directory has no such module"
                        "{tag}module {key} was LOADED by the fresh run too — its cache directory was not empty (a fault of this test's setup)"
                        "{tag}module {key} was LOADED by the fresh run too — its cache directory was not empty (a fault of this test's setup)"
                        "{tag}module {key} was LOADED warm (its artifact: {declarations} declarations, all admitted) but fresh it is {} with {} declaration(s), {} of them axioms (its report, first 12 lines):\n{}",
                        "{tag}module {key} was LOADED warm from a file in part ({declarations} declarations admitted, {} skipped), but fresh it has {} declaration(s), {} of them axioms and {} not admitted; the rows of those, fresh and warm:\n{}",
                        "{tag}module {key} was LOADED warm from a file in part with notes that are not the fresh run's:\nfresh: {:?}\nwarm:  {:?}",
                        "{} / {old} ({occurrences} other occurrence(s))",
                        "{} / λ {old} ({} other occurrence(s))",
                        "{}.",
                        "{}: the check's record names {module}, which is no module file that the reference run read",
                        "{}: use {written} needs no module file that the reference run read: learn_files finds it otherwise than the session did",
                        "{}{}{}",
                        && alone(p.src[at + 1..].chars().next())
                        && b1 <= a2
                        && let Expr::Arrow { dom, cod, .. } = p.cst.expr(*ty)
                        && p.src[a1..b1] != p.src[a2..b2]
                        && x.written_type == y.written_type
                        &format!("pub use kids.Other as {k}\n"),
                        &item_diffs(&f.items, &b.items, "before")
                        &laid.join("src/M/G.antt"),
                        &p.src[p.end(n1)..p.start(n2)],
                        (d.strip_prefix("def ").or(d.strip_prefix("record ")))?
                        (dd.cons.items.iter())
                        (definition(g1), definition(g2)),
                        (Kind::BodyRetyped, false),
                        (Kind::Comment, false),
                        (Kind::Comment, true),
                        (n + 1).to_string(),
                        (rd.fields.items.iter())
                        (Some((t1, n1)), Some((t2, n2))) if t1 == t2 && named_below(n1) && named_below(n2)
                        (with_it.contains(&kind) && left_out.iter().any(|n| Some(&**n) == of))
                        (y.to_string(), x.to_string())
                        )),
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ),
                        );
                        ..
                        ..
                        ..self.ws.opts(None)
                        .any(|t| p.start(t) >= g2.end && p.text(t) == n)
                        .collect();
                        .collect();
                        .collect::<Vec<_>>()
                        .extend(load_floor(&tag, &cache0_entries, &ff, &fw));
                        .filter(|(_, f)| {
                        .filter_map(|item| match item {
                        .get(key)
                        .is_none_or(|b| b.text != f.text || b.items != f.items);
                        .iter()
                        .join(" ")
                        .lines()
                        .map(|&n| p.text(n))
                        .map(|(file, _)| file)
                        .map(|i| TokIx(i as u32))
                        .next()
                        .to_string()
                        .unwrap_or("");
                        .unwrap_or(&whole)
                        // (the token that begins the field's line: its `pub`, if it has one)
                        // a trailing comment at the end of one of the group's lines
                        _ => "Type 0".into(),
                        _ => local(i) != local(j),
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => None,
                        _ => Vec::new(),
                        _ => {
                        a,
                        a1,
                        above.extend(self.ws.reach(file).into_iter().map(Path::to_path_buf));
                        above.insert(file.clone());
                        antt_elab::cst::Binder::Implicit(tb) if implicit => tb.names.clone(),
                        antt_elab::cst::Binder::Typed(tb) if !implicit => tb.names.clone(),
                        antt_elab::cst::LamBinder::Name(t) => Some(*t),
                        artifact_diff(fa, wa)
                        artifact_sans_reads(fa) != artifact_sans_reads(wa)
                        at + A_LINE_TO_ADD.len(),
                        at + line.len(),
                        at,
                        at,
                        b,
                        b2,
                        block: p.block_of(d),
                        body: p.expr_range(*body),
                        braces(line),
                        c.messages.extend(f);
                        c.messages.extend(load_floor(&tag, &start, &fresh, &with));
                        c.messages.extend(same_places(&tag, &unasked, &with));
                        c.messages.push(format!(
                        c.messages.push(format!(
                        c.messages.push(format!(
                        c.messages.push(format!(
                        ConDecl::Con { names, .. } => Some(p.text(names[0])),
                        ConDecl::Con { names, .. } => Some(p.text(names[0])),
                        ConDecl::Con { names, ty, .. }
                        ConDecl::Con { names, ty, .. } => match p.cst.expr(*ty) {
                        continue;
                        continue;
                        continue;
                        continue;
                        ctx,
                        d.status == antt_elab::session::Status::Admitted && !d.assumed
                        Decl::Def { body, wh: None, .. } => Some((k + 1, p.expr_range(*body))),
                        Decl::Sig { .. }
                        end,
                        f.axioms.len(),
                        f.axioms.len(),
                        f.decls,
                        f.decls,
                        f.not_admitted,
                        f.noted == w.noted
                        f.noted_of_the_admitted, w.noted
                        f.origin.words(),
                        f.origin.words(),
                        fa != wa
                        FieldDecl::Field {
                        FieldDecl::Field {
                        FieldDecl::Field { name, ty, .. } => Some((*name, p.expr_range(*ty))),
                        files_under(dir, dir, &mut found);
                        fixities.extend(dd.cons.items.iter().filter_map(|c| match c {
                        fixities.extend(rd.fields.items.iter().filter_map(|f| match f {
                        for (i, edit) in edits.into_iter().enumerate() {
                        for (key, m) in with.iter().filter(|(_, m)| m.own && !m.stands) {
                        for (key, m) in with.iter().filter(|(_, m)| m.own && !m.stands) {
                        for (kind, in_the_same_file) in then {
                        for it in items {
                        format!(" {l}"),
                        format!(" {{{l}}}"),
                        format!("({inner})"),
                        format!("above {} (constructor {c})", p.head_name(g.head)),
                        format!("above {} (constructor {c})", p.head_name(g.head)),
                        format!("data {}", p.text(dd.name)),
                        format!("pub data {d} : Type 0 where\n  {c} : {d}\n\n"),
                        format!("record {}", p.text(rd.name)),
                        format!("{c} ({})", &p.src[a..b]),
                        format!("{indent}-- (oracle) a comment above\n"),
                        format!("{indent}data {d} : Type 0 where\n{indent}  {c} : {d}\n\n"),
                        format!("{} / clause {}", p.text(*name), k + 1),
                        format!("{} as {local}", p.text(name))
                        format!("{} ↔ {}", p.head_name(g1.head), p.head_name(g2.head)),
                        format!("{}{}{}", &p.src[a2..b2], &p.src[b1..a2], &p.src[a1..b1]),
                        found
                        g.start,
                        g.start,
                        g.start,
                        g.start,
                        g.start,
                        g.start,
                        g1.start,
                        g2.end,
                        head: d,
                        if !ends.is_empty() {
                        if &p.src[a1..b1] == t && &p.src[a2..b2] == t {
                        if b1 == a2 {
                        if f.accepted { "accepted" } else { "NOT accepted" },
                        if let Some(&(_, end, ty, first)) = cons.first() {
                        if let Some((start, text)) = run.take() {
                        if let Some(b) = wh {
                        if let Some(g) = mine.last_mut() {
                        if let Some(g) = mine.last_mut() {
                        if matches!(mark, Mark::Instance) == instance
                        indent(&f.text.lines().take(12).collect::<Vec<_>>().join("\n"))
                        indent(&text_diff(&f.amiss.concat(), &w.amiss.concat(), "warm  "))
                        indent(&text_diff(ft, wt, "warm  "))
                        inner,
                        internal::none(internal::in_checked(&self.ws.rel(file), &checked));
                        key.split_once(':').map_or(key.as_str(), |(_, name)| name)
                        key: key.clone(),
                        kind.name()
                        Kind::BodyHole => "?".into(),
                        Kind::BodyParens => format!("({})", &p.src[a..b]),
                        Kind::ConstructorFieldDoubled => {
                        Kind::ConstructorFieldsSwapped => {
                        Kind::ItemsSwapped => true,
                        Kind::SameSpelledLeavesSwapped => {
                        kw,
                        let ((a1, b1), (a2, b2)) = (p.expr_range(*dom), p.expr_range(*cod));
                        let ((a1, b1), (a2, b2)) = (range(i), range(i + 1));
                        let ((a1, b1, _, n1), (a2, b2, _, n2)) = (cons[i], cons[i + 1]);
                        let (_, _, f) = reuse_check(&tag, &before, &fresh, &with, false);
                        let (a, _) = p.decl_toks(*inner);
                        let (a, _) = p.decl_toks(g.head);
                        let (a, b) = if i + 1 < elems.len() {
                        let (a, b) = range(i);
                        let (a, b, _, n) = cons[rng.below(cons.len())];
                        let (other, swapped, pairs) = ws.run_dir_named(&dir, how);
                        let can_stand = |key: &String| {
                        let can_stand = |key: &String| {
                        let Decl::Def { lhs, .. } = p.cst.decl(c) else {
                        let dir = cache(&format!("{how:?}"));
                        let edits = b.ws.every_edit(kind, &mut rng, None);
                        let end = p.start(p.decl_toks(*inner).0);
                        let ends: Vec<usize> = p.src[g.start..g.end]
                        let Expr::Seq(items) = p.cst.expr(*lhs) else {
                        let file = std::env::var("ANTT_ORACLE_FILE").unwrap_or_default();
                        let i = i.min(elems.len() - 2);
                        let i = rng.below(cons.len() - 1);
                        let in_part = |m: &&ModSnap| {
                        let items = (o.using.items.iter())
                        let made: BTreeSet<&Path> = (with.values())
                        let made: BTreeSet<&Path> = (with.values())
                        let mut found = BTreeMap::new();
                        let mut rng = Rng::for_scenario(seed, &[tree.label, kind.name(), "every"]);
                        let names: BTreeSet<&String> =
                        let next = own.iter().rev().find(ready);
                        let of = name.split(' ').next();
                        let other_files = files(&dir);
                        let over_a_hole = |m: &&ModSnap| m.own && m.stands && m.rests_on_a_hole;
                        let over_a_stop = self.ws.over_a_stop(&with);
                        let over_a_stop = self.ws.over_a_stop(&with);
                        let reached_by_one_that_is_made = |m: &ModSnap| {
                        let reached_by_one_that_is_made = |m: &ModSnap| {
                        let ready = |m: &&&str| {
                        let site = format!("record {} / {}", p.text(rd.name), p.text(name));
                        let site = format!("ruleset {set} / {}", text(i));
                        let stack =
                        let stood = with.values().filter(over_a_hole).count();
                        let stood = with.values().filter(|m| m.own && m.stands).count();
                        let stood_in_part = with.values().filter(in_part).count();
                        let tag = format!("{} {how:?}: ", tree.label);
                        let text =
                        let text =
                        let turned = match text(i).strip_prefix('←') {
                        line.to_string(),
                        line.trim().to_string(),
                        lists.push((format!("open for {}", p.text(o.using.items[0].name)), items));
                        mark: Mark::Abbreviation,
                        mark: Mark::Abbreviation,
                        mark: Mark::Instance | Mark::Pattern,
                        match p.cst.expr(at) {
                        match shared {
                        matches!(binders.first(), Some(antt_elab::cst::Binder::Typed(_)))
                        mine.push(Group {
                        mine.push(Group {
                        name,
                        name: *name,
                        named.push(*next.expect("the imports of a library form no cycle"));
                        None => (w, 0),
                        None => mk(p.start(*name), p.start(*name), "pub ".into(), site),
                        noted
                        original: read(p),
                        out.push(mk(
                        out.push(mk(
                        out.push(mk(
                        out.push(mk(
                        out.push(mk(
                        out.push(mk(
                        out.push(mk(a, b, String::new(), format!("{dname} / {}", p.text(n))));
                        out.push(mk(a, b, String::new(), site));
                        out.push(mk(a, b, turned, format!("ruleset {set} / {}", text(i))));
                        out.push(mk(at, at + 1, "(s z)".into(), p.head_name(d)));
                        out.push(mk(p.start(*kw), end, String::new(), site));
                        out.push(mk(start, end, String::new(), site));
                        OUTSIDE_HELD.fetch_add(1, Ordering::Relaxed);
                        own: m.own,
                        p.cst.decl(p.unmarked(g.head)),
                        p.end(f.level),
                        p.end(name),
                        p.end(name),
                        p.end(tb.close),
                        p.head_name(d),
                        p.start(f.level),
                        p.start(lp.close),
                        p.start(lp.close),
                        p.start(tb.open),
                        p.text(*name)
                        p.text(*name).into(),
                        p.text(n1)
                        p.text(n2),
                        p.text(name).into(),
                        p.text(name).into(),
                        p.text(name).to_string()
                        panic!("ANTT_ORACLE_TREES: no tree `{w}` (known: {known})")
                        path.display()
                        path.display()
                        places(&f.noted) == places(&w.noted)
                        record_info: true,
                        resolutions: std::sync::OnceLock::new(),
                        return true;
                        said.push((
                        shard + 1
                        site,
                        sites.len() - 1
                        Some((ks, r)) => (
                        Some(kw) => mk(p.start(*kw), p.start(*name), String::new(), site),
                        start,
                        STOOD.fetch_add(stood, Ordering::Relaxed);
                        STOOD_IN_PART.fetch_add(stood_in_part, Ordering::Relaxed);
                        STOOD_OVER_A_HOLE.fetch_add(stood, Ordering::Relaxed);
                        String::new(),
                        text,
                        w.amiss.len(),
                        w.origin.words(),
                        w.origin.words(),
                        walk(p, &b.items, Ctx::Mutual, out);
                        walk(p, &body.items, Ctx::Module, out);
                        while let Some((file, f)) = own.get(next.fetch_add(1, Ordering::Relaxed)) {
                        written_type: &p.src[ta..tb],
                        wrong.extend(
                        wrong.extend(compare(&tag, &usual, &other, false).messages);
                        {
                        |(name, public): (TokIx, bool)| (toks.text(src, name).to_string(), public);
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        }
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
                        } if p.line_of(*name) != p.line_of(rd.fields.kw) => Some((
                        } if p.line_of(*name) != p.line_of(rd.fields.kw) => {
                        })
                        })
                        }))
                        }))
                        });
                        });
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
                    !matches!(d.status, Status::Admitted | Status::Axiom)
                    !matches!(d.status, Status::Admitted | Status::Axiom)
                    "a glob's row",
                    "a row",
                    "abbrev pub x : Type 2\nx = Type 1\n",
                    "an item",
                    "infixl" => "infixr",
                    "its report changed:\n{}",
                    "its report is unchanged but its kernel items, or its entries in the elaborator's table, changed:\n{}",
                    "module {key} has no cache entry where this test looks for it (Cache::path_of)"
                    "module {key} was not elaborated and cached but {} — every module of the tree must check clean (all declarations admitted) for the oracle to use it",
                    "module {key} was not loaded from the cache but {}",
                    "pub mod G\npub from kids.M.G use *\n".to_string(),
                    "{k}, {scene}: the tree as laid is refused"
                    "{tag}module {key} has a cache entry after the fresh run and none after the warm one"
                    "{UNASKED}module {key} was not left unopened but {} (ANTT_CACHE_DEBUG=1 says why)",
                    "{{\"kind\":{},\"site\":{},\"file\":{},\"start\":{},\"end\":{},\"text\":{}}}",
                    "{} {}",
                    "{}: a module file of the tree that does not parse: {}",
                    "{}{}{}",
                    && !f.stopped
                    && !w.amiss.is_empty()
                    && f.amiss == w.amiss;
                    && f.decls == *declarations + f.axioms.len() + f.not_admitted
                    && let Ok(n) = p.text(f.level).parse::<u32>()
                    && matches!(
                    &p.src[g1.end..g2.start],
                    &p.src[g1.start..g1.end]
                    &p.src[g2.start..g2.end],
                    &src.join(childs_file),
                    (
                    ("ByName.antt", reader("use kids.M as Q\n\n", "Q")),
                    ("ByPath.antt", reader("", "kids.M")),
                    ("ByRow.antt", reader("", "kids.Passes.MM")),
                    ("Lib.antt", LIB.to_string()),
                    ("M.antt", m("")),
                    ("Passes.antt", "pub use kids.M as MM\n".to_string()),
                    (0, _) => spellings.clone(),
                    (0..p.toks.len())
                    (_, 0) => Vec::new(),
                    (_, n) => vec![spellings[rng.below(n)]],
                    (_, Some(alias)) => p.text(alias),
                    (b.rows, b.failures)
                    (b.rows, b.failures)
                    (name, None) => last_segment(p.text(name)),
                    (None, _) => {
                    (p.start(a), p.end(b))
                    (said, wrong)
                    (Some(held), None) => run = Some((at, held.to_string())),
                    (Some(held), Some((_, text))) => text.push_str(held),
                    (span(i - 1).1, span(i).1)
                    (span(i).0, span(i + 1).0)
                    (whole.strip_prefix(&format!("{name}.")))
                    )
                    )
                    )
                    )
                    )
                    )
                    )),
                    )),
                    )),
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    );
                    );
                    );
                    ..
                    ..mk(
                    .and_then(|entry| entry.split_once(' '))
                    .and_then(|m| self.project.path_of(&m))
                    .and_then(|name| self.project.module_named(&name))
                    .clauses_of(d)
                    .collect()
                    .collect(),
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
                    .collect();
                    .collect();
                    .collect::<Vec<_>>()
                    .collect::<Vec<_>>()
                    .cons
                    .enumerate()
                    .expect("spawning a thread");
                    .fields
                    .filter(|&(i, j)| match kind {
                    .filter(|&t| p.text(t) != "_")
                    .filter(|(key, _)| asked.contains_key(*key))
                    .filter(|d| d.status == antt_elab::session::Status::Axiom)
                    .filter(|t| self.files.contains_key(t));
                    .filter_map(|(k, &c)| match p.cst.decl(c) {
                    .filter_map(|b| match b {
                    .filter_map(|c| match c {
                    .filter_map(|c| match c {
                    .filter_map(|f| match f {
                    .filter_map(|f| match f {
                    .filter_map(|f| match f {
                    .find(|b| matches!(b, antt_elab::cst::Binder::Implicit(_)))
                    .flat_map(|b| match b {
                    .flat_map(|i| (i + 1..items.len()).map(move |j| (i, j)))
                    .into_iter()
                    .into_iter()
                    .is_some_and(|(kind, name)| {
                    .items
                    .items
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .join(" ")
                    .join(", ")
                    .map(Path::to_path_buf)
                    .map(|&n| self.text(n))
                    .map(|(key, f)| (key.clone(), f.clone()))
                    .map(|(s, e)| (s, e, new.clone()))
                    .map(|(s, e)| (s, e, new.clone()))
                    .map(|d| d.depends_on_axioms.clone())
                    .map(|k| k.name())
                    .map(|leaf| last_segment(p.text(leaf.local())))
                    .map_or(rd.fields.kw, |item| self.cst.last_of_a_field(item));
                    .spawn_scoped(scope, || {
                    .stack_size(antt_terms::STACK_BYTES)
                    // ([`compare`] knows the run that was not asked for the session by its tag)
                    // (`file_before` was taken just before this edit)
                    // (a group inside the group and a leaf marked `syntax` stay where they are)
                    // (a held text may hold a `use` line too: the fixture's module StandsUnder)
                    // (a module that has no checked file is made again in every run)
                    // (a run without the record keeps a module where a stale file's path put it, and a run from nothing does not)
                    // (an earlier edit of the scenario may have left this text, or one that it imports, ill typed)
                    // (the line stands under its signature, and goes with it as the clauses do; first in a
                    // (the two rules on reuse speak of the first run after an edit: the next finds what that one wrote)
                    // (with the comma that separates it from a neighbor; `(e)` is a list of one)
                    // `mutual` block it is the block's)
                    // a chain's later kind with no site left: the earlier steps stand as checked
                    // and in puns `{old}` (rewritten `{new = old}`, keeping the pattern variable)
                    // bytes are where those are compared whole)
                    // down the written type: the unnamed fields `A →`, and the first implicit binder
                    // is admitted whole above such a module. Only a module with a refusal of its own, or with no file, is made again; and such a module
                    // kinds and places always, and the same words unless a session of another
                    // made again; and such a module opens what it reaches, which is then visited, and kept.
                    // opens what it reaches, which is then visited, and kept.
                    // shape wrote the cache (a note's text is printed text: `artifact_sans_reads`;
                    // the clauses of this signature name the binder in labels `{old = pat}` (renamed)
                    // the notes its artifact kept are the fresh run's: the same declarations,
                    // the warm cache here is the DIRECTORY run's: another session shape
                    // With nothing edited since the run before, every module stands from whose file it can be taken, one that states a hole or rests on one too. Only a module with no file is
                    // With nothing edited since the run before, every module stands from whose file it can be taken: also one that waits for a refused declaration, and one that
                    // within one shape the words are held to the fresh run's, as the artifact's
                    0 => out.push(mk(
                    1 => out.push(mk(g.start, g.start, "\n".into(), name)),
                    ];
                    _ => "infixl",
                    _ => (item(items[i].0, local(j)), item(items[j].0, local(i))),
                    _ => continue,
                    _ => continue,
                    _ => false,
                    _ => mine.push(Group {
                    _ => None,
                    _ => None,
                    _ => {
                    _ => {
                    _ => {}
                    _ => {}
                    _ => {}
                    _ => {}
                    _ => {}
                    _ if !matches!(p.cst.decl(p.unmarked(g.head)), Decl::Sig { .. }) => {}
                    _ if instance || abbrev => out.push(mk(first, first, word.into(), site)),
                    a,
                    a,
                    a1,
                    a1,
                    antt_elab::artifact::NotedDecl::of(&admitted)
                    antt_elab::artifact::Validity::StandsAsJudged
                    as_laid.values().all(|m| m.accepted),
                    b,
                    b,
                    b2,
                    b2,
                    body,
                    break;
                    c.absorb(compare(&tag, &ff, &fw, true));
                    c.absorb(compare(&tag, &fresh, &with, false));
                    c.bytes += 1;
                    c.messages
                    c.messages.extend(f);
                    c.messages.extend(under_the_flag(&tag, fresh, &with));
                    c.messages.push(format!(
                    c.messages.push(format!(
                    c.messages.push(format!(
                    c.messages.push(format!(
                    c.messages.push(format!(
                    c.messages.push(format!(
                    c.messages.push(format!(
                    c.messages.push(format!(
                    c.messages.push(format!(
                    c.messages.push(format!(
                    chains.push((ks.split('+').map(kind).collect(), rep));
                    checked.resolutions
                    ConDecl::Con { ty, .. } => self.cst.expr_toks(*ty).1,
                    ConDecl::Fixity(f) => *f.names.last().unwrap_or(&f.level),
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    copies: &[],
                    copy_dir(&cache, &unasked);
                    copy_dir(&self.cache0, &cw);
                    copy_dir(&self.cache_with_record, &flag_cache);
                    copy_dir(&self.cache_with_record, &record_cache);
                    cut_short = format!(" (no site for {} after that)", kind.name());
                    d = *inner;
                    dd.cons.items.iter().filter_map(|c| match c {
                    dd.cons.items.iter().filter_map(|c| match c {
                    Decl::Data(dd) => (dd.name, &dd.levels),
                    Decl::Data(dd) => Some(dd),
                    Decl::Data(dd) => Some(dd),
                    Decl::Data(dd) => {
                    Decl::Data(dd) if kind == Kind::ConstructorNamesSwapped => (
                    Decl::Def { wh, .. } => {
                    Decl::Def { wh: Some(b), .. } => walk(p, &b.items, out),
                    Decl::Fixity(f) => fixities.push(f),
                    Decl::Marked {
                    Decl::Marked {
                    Decl::Marked {
                    Decl::Marked { kw, mark, inner }
                    Decl::Module { body, .. } => walk(p, &body.items, out),
                    Decl::Module { body, .. } => {
                    Decl::Mutual(b) => walk(p, &b.items, out),
                    Decl::Mutual(b) => {
                    Decl::Record(rd) => (rd.name, &rd.levels),
                    Decl::Record(rd) => {
                    Decl::Record(rd) if kind == Kind::FieldNamesSwapped => (
                    Decl::Sig { .. } => {
                    Decl::Sig { name, levels, .. } => (*name, levels),
                    Decl::Unfolding { .. } => {
                    Decl::Use(_) | Decl::Mod { .. } | Decl::Open(_) => {}
                    defs.push(Bare {
                    e.end,
                    e.message.finding()
                    e.start,
                    every_kind_has_a_site: false,
                    Expr::Arrow { .. } => true,
                    Expr::Pi { binders, .. } => {
                    f.names
                    false => format!("{header}pub t : {m}.{k} → Type 1\nt = {m}.{k}.x\n"),
                    for &kind in &singles {
                    for (i, edit) in edits.into_iter().enumerate() {
                    for (start, end, name) in fields {
                    for c in p.clauses_of(d) {
                    for file in beneath {
                    for how in [Named::Backward, Named::LatestFirst] {
                    format!(
                    format!(
                    format!(
                    format!(
                    format!("(no site for {})", kind.name()),
                    format!("above {}", p.head_name(g.head)),
                    format!("above {}", p.head_name(g.head)),
                    format!("as {} ↔ as {}", p.text(x), p.text(y)),
                    format!("infixl 6 ◌{f}◌\npub ◌{f}◌ : Type 1 → Type 1 → Type 1\na {f} b = a\n\n")
                    format!("pub record {k} : Type 2 where\n  pub x : Type 1\n"),
                    format!("pub use kids.Other as {k}\n"),
                    format!("pub {f} : Type 1\n{f} = Type 0\n\n")
                    format!("use {} / {dropped}", p.text(path)),
                    format!("{child}{header}\n{body}\nabbrev pub y : Type 1\ny = Type 0\n")
                    format!("{first}{}{second}", &p.src[b1..a2]),
                    format!("{indent}{f} : Type 1\n{indent}{f} = Type 0\n\n")
                    format!("{line} / {x} ↔ {y}"),
                    format!("{what} / {} ↔ {} (names)", p.text(n1), p.text(n2)),
                    format!("{} (bodies of clauses {k1} and {k2})", p.text(*name)),
                    format!("{}{}{}", p.text(y), &p.src[p.end(x)..p.start(y)], p.text(x)),
                    format!("λ {x}. ({}) {x}", &p.src[a..b]),
                    g.start,
                    g.start,
                    g.start,
                    g.start,
                    hi,
                    hi,
                    if !matches!(g.ctx, Ctx::Top | Ctx::Module) {
                    if !same {
                    if !same_places(&tag, &fresh, &with).is_empty() {
                    if alone(p.src[..at].chars().next_back())
                    if first {
                    if had_a_file && unasked.get(key).is_some_and(|u| !u.origin.loaded()) {
                    if if cross_shape {
                    if last_segment(p.text(name)) == local {
                    if let ConDecl::Con { names, ty, .. } = c
                    if let Decl::Open(o) = p.cst.decl(d) {
                    if matches!(mark, Mark::Pub) {
                    if moved {
                    if p.src[a1..b1] != p.src[a2..b2] {
                    if p.src[a1..b1] != p.src[a2..b2] {
                    if round == 1 {
                    if round > 1 {
                    if round > 1 {
                    if self.tree.label == INCR.label && f.own {
                    if self.tree.label == INCR.label {
                    if self.tree.label == INCR.label {
                    if self.ws.files[file].own && !asked.contains_key(key) {
                    if x.block == y.block
                    indent(
                    indent(&text_diff(&f.text, &b.text, "before"))
                    json(&e.site),
                    json(&e.text)
                    json(file.strip_prefix(above).expect("a file of the copy")),
                    json(kind.name()),
                    Kind::ConstructorAdded => {
                    Kind::ConstructorRemoved if cons.len() >= 2 => {
                    Kind::ConstructorsReordered if cons.len() >= 2 => {
                    Kind::ItemsSwapped | Kind::SameSpelledLeavesSwapped => {
                    Kind::SetMemberDropped => {
                    Kind::SetMembersSwapped => {
                    label.clone(),
                    label: "kids",
                    last_resort: shared.is_none(),
                    let ((a1, b1), (a2, b2)) = (x.body, y.body);
                    let ((n1, (a1, b1)), (n2, (a2, b2))) = (w[0], w[1]);
                    let ((n1, (a1, b1)), (n2, (a2, b2))) = (w[0], w[1]);
                    let (_, _, f) = reuse_check(&tag, file_before, &ff, &fw, cone_grew);
                    let (a, b) = items[k].span_tokens();
                    let (a, b) = p.expr_range(*body);
                    let (a, b) = p.expr_range(*body);
                    let (a, b) = p.expr_range(*ty);
                    let (a, b) = p.expr_range(*ty);
                    let (a, b, text) = p.pub_toggled(d);
                    let (a, b, text) = p.pub_toggled(g.head);
                    let (ks, rep) = match w.split_once('#') {
                    let (mut doms, mut implicit, mut at) = (Vec::new(), None, *ty);
                    let (mut said, mut wrong) = (Vec::new(), Vec::new());
                    let (name, src) = (&project.libraries[k].name, project.libraries[k].src().expect("a library of files").display());
                    let (ta, tb) = p.expr_range(*ty);
                    let (ta, tb) = p.expr_range(ty);
                    let (toks, cst) = antt_elab::parse_file(src, self.ws.stack).ok()?;
                    let _ = std::fs::remove_dir_all(&b.ws.scratch);
                    let _ = std::fs::remove_dir_all(&b.ws.scratch);
                    let _ = std::fs::remove_dir_all(&cb);
                    let _ = std::fs::remove_dir_all(&cf);
                    let _ = std::fs::remove_dir_all(&cw);
                    let _ = std::fs::remove_dir_all(&nothing);
                    let _ = std::fs::remove_dir_all(&ws.scratch);
                    let admitted = |d: &&antt_elab::session::DeclReport| {
                    let admitted: Vec<_> = m.decls.iter().filter(admitted).cloned().collect();
                    let at = a + k;
                    let below = format!(
                    let beneath: Vec<&PathBuf> = (self.ws.files.iter())
                    let broken = Kind::BodyRetyped;
                    let c = spellings[rng.below(spellings.len())];
                    let cache = |label: &str| ws.scratch.join(label);
                    let cb = self.dir("file-before");
                    let cf = self.dir("file-fresh");
                    let checked = antt_elab::session::check_path(file, &src, opts);
                    let ConDecl::Con { names, ty, .. } = c else {
                    let cone_grew = matches!(kinds[i], Kind::UseLineAdded | Kind::HeldTextAdded);
                    let cw = self.dir("file-warm");
                    let Decl::Def { body, .. } = p.cst.decl(clause) else {
                    let edits = b.ws.every_edit(broken, &mut rng, None);
                    let end = p.line_end(p.expr_range(last_ty).1);
                    let f = p.fresh("fld'oracle");
                    let fb = self.ws.run_file(&t, Some(&cb));
                    let ff = self.ws.run_file(t, Some(&cf));
                    let FieldDecl::Field { public, name, .. } = f else {
                    let files = |dir: &Path| {
                    let fresh = ws.run_dir(Some(&ws.scratch.join(format!("fresh-{step}"))));
                    let fw = self.ws.run_file(t, Some(&cw));
                    let had_a_file = before.get(key).is_some_and(|b| b.accepted);
                    let indent = p.indent_of(p.decl_toks(g.head).0);
                    let inner = &p.src[p.end(tb.open)..p.start(tb.close)];
                    let key = &self.ws.files[file].key;
                    let leaves = (items.iter())
                    let line =
                    let line = format!("{}{f} : {}\n", p.indent_of(first), &p.src[ta..tb]);
                    let line = p.src[at + A_LINE_TO_ADD.len()..]
                    let made = self.ws.run_dir_with_holes(&nothing, true);
                    let moved = before
                    let mut b = Bench::new(&INCR, purpose, seed, 1, stack);
                    let mut b = Bench::new(tree, purpose, seed, 1, stack);
                    let mut named = own.clone();
                    let mut named: Vec<&str> = Vec::new();
                    let mut rng = Rng::for_scenario(seed, &[INCR.label, broken.name(), "every"]);
                    let mut serial = 0;
                    let mut serial = 0;
                    let not_asked = ws.run_dir_unasked(&unasked);
                    let nothing = self.dir("flag-fresh");
                    let opts = CheckOptions {
                    let places = |noted: &[antt_elab::artifact::NotedDecl]| {
                    let purpose = format!(
                    let purpose = format!("every edit, thread {} of {threads}", shard + 1);
                    let same = if cross_shape {
                    let site = format!("data {} / {}", p.text(dd.name), p.text(names[0]));
                    let site = format!("record {} / {}", p.text(rd.name), p.text(*name));
                    let tag = format!("{step}(single-file check of {}) ", self.ws.rel(t));
                    let tag = format!("{step}{FLAGGED}(run {round}) {UNASKED}");
                    let tag = format!("{step}{RECORD}(run {round}) {UNASKED}");
                    let tag = |run: &str| format!("{k}, {scene}, {what}: {run}");
                    let text = match kind {
                    let then = [
                    let unasked = ws.scratch.join(format!("unasked-{step}"));
                    let usual = ws.run_dir(Some(&cache("usual")));
                    let usual_files = files(&cache("usual"));
                    let warm = ws.run_dir(Some(&cache));
                    let whole = self.project.name_of(&m);
                    let with = self.ws.run_dir_unasked(&record_cache);
                    let with = self.ws.run_dir_with_holes(&flag_cache, false);
                    let ws = Ws::new(tree, stack);
                    lhs,
                    lines,
                    lists.push((format!("use {}", p.text(path)), leaves));
                    lo,
                    lo,
                    loop {
                    m.origin.words()
                    m.origin.words()
                    m.origin.words()
                    made
                    match kind {
                    matches!(
                    ModuleFile {
                    named
                    named
                    named.reverse();
                    named.sort();
                    None => assert!(
                    None => assert!(
                    None => out.push(mk(
                    None => self.cst.expr_toks(*body).1,
                    ok,
                    only: None,
                    out.push(match public {
                    out.push(mk(
                    out.push(mk(
                    out.push(mk(
                    out.push(mk(
                    out.push(mk(
                    out.push(mk(
                    out.push(mk(
                    out.push(mk(
                    out.push(mk(a, b, "Type 0".into(), p.text(*name).into()));
                    out.push(mk(a, b, text, p.head_name(d)));
                    out.push(mk(a, b, text, p.head_name(d)));
                    out.push(mk(a, b, text, p.head_name(g.head)));
                    out.push(mk(end, end, line, format!("record {}", p.text(rd.name))));
                    out.push(mk(g.start, g.end, String::new(), p.head_name(g.head)));
                    outside: Some(Box::leak(laid.display().to_string().into_boxed_str())),
                    p.clone(),
                    p.cst.decl(g.head),
                    p.end(n2),
                    p.end(y),
                    p.start(n1),
                    p.start(x),
                    p.text(*name).into(),
                    p.text(f.kw),
                    pairs += 1;
                    path.display(),
                    PORTS.iter().find(|t| t.label == w).unwrap_or_else(|| {
                    println!("INCREMENTAL-ORACLE: skipping library {name}: its source folder {src} is not in the copy (ANTT_ORACLE_SKIP left it out, or ANTT_ORACLE_OUTSIDE lacks it)");
                    put(
                    put(&laid.join("src").join(file), &text);
                    result = *cod;
                    root: "",
                    self.failures.push(format!(
                    self.start(*kw),
                    self.start(self.decl_toks(*inner).0),
                    self.tree.label,
                    singles.push(kind(w));
                    Some(
                    Some(&target) => _ = edges.insert((target.clone(), path.clone())),
                    Some((&p.src[a..b], p.text(*name)))
                    Some(b) => b.items.last().map_or(b.kw, |&i| self.decl_toks(i).1),
                    Some(cst.mods().into_iter().map(line).collect::<Vec<_>>())
                    Some(lp) => out.push(mk(
                    Some(t) => _ = edges.insert((t, path.clone())),
                    step += 1;
                    String::new(),
                    String::new(),
                    String::new(),
                    String::new(),
                    String::new(),
                    swapped += usize::from(place(&checked, a) > place(&checked, b));
                    targets.push((t, fb));
                    text,
                    text,
                    text,
                    text,
                    text,
                    todo.push(i);
                    true => format!("{header}pub t : Type 1\nt = {m}.{k}.x\n"),
                    use antt_elab::session::Status;
                    use antt_elab::session::Status;
                    UseTree::Group { .. } => None,
                    UseTree::Leaf { alias, .. } => alias.map(|(_, alias)| alias),
                    wh: None,
                    while named.len() < own.len() {
                    wrong.extend(compare(&tag(""), &fresh, &warm, false).messages);
                    wrong.extend(compare(&tag(UNASKED), &fresh, &not_asked, false).messages);
                    {
                    {
                    {
                    {
                    | antt_elab::session::Verdict::AcceptedWithAxioms
                    |k: usize| (p.start(items[k].0), p.end(items[k].1.unwrap_or(items[k].0)));
                    |m: &ModSnap| m.path.as_ref().is_some_and(|path| !above.contains(path));
                    || (self.tree.label == LIB.label && kind.may_lack_a_site_in_lib());
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } =>
                    } => {
                    } => {}
                    } else {
                    } else {
                    } else {
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    }),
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
                !(earlier.own && m.own),
                !of_one_left_out
                "--ignored incremental_oracle_ports (with ANTT_ORACLE_TREES={})",
                "assumed",
                "axiom",
                "body",
                "def",
                "field",
                "first differing header line:\n    fresh | {}\n    warm  | {}",
                "in-a-block",
                "kinds {}",
                "library {name}, asked for {roots:?}: the check started over"
                "library {name}: the check started over: a file of an honest cache that it had left unopened could not be loaded when it was wanted (ANTT_CACHE_DEBUG=1 says which)"
                "module {} is in two sessions of the run",
                "printed-by",
                "record",
                "{line}: no pair changed order, so this test compared one order with itself. Check how `check_modules` orders the modules that it is given."
                "{rerun}\n{}\n  - {}",
                "{tag}module {key} ({} fresh, {} warm): fresh it rests on {:?}; warm, on {:?}",
                "{tag}module {key} ({} fresh, {} warm): fresh its verdict is {} and its axioms are {:?}; warm, {} and {:?}",
                "{tag}module {key} ({} fresh, {} warm): {} kernel item(s) or entries of the elaborator's table differ (first {} shown):\n{}",
                "{tag}module {key} ({}): what is told of its holes differs.\n    fresh | {}\n    over the cache | {}",
                "{tag}module {key} does not stand as judged, with nothing edited (ANTT_CACHE_DEBUG=1 tells of those that do)"
                "{tag}module {key} does not stand as judged, with nothing edited since the runs without the flag"
                "{tag}module {key}'s checked file differs: {}",
                "{tag}module {key}'s fresh artifact is identical to the cached one, yet the warm run did not load it ({}) — less reuse than today's whole-module rule gives",
                "{tag}module {key}: fresh {:?} with the axioms {:?}, over the cache {:?} with {:?}",
                "{} (no edit; the bench for {}):\n  - {}",
                "{} is a module of two libraries",
                "{} {}",
                && !(r.occurrence.start as usize == bs && r.occurrence.end as usize == be)
                && r.site.span.end as usize == be
                && r.site.span.start as usize == bs
                &checked.globals,
                &checked.globals,
                &checked.globals,
                &checked.table,
                &checked.table,
                &checked.table,
                &cst,
                &f.original,
                &FEATURES,
                &m.checked_file,
                &mut modules,
                &mut snap,
                &mut snap,
                &mut snap,
                &self.project.name_of(&from),
                &toks,
                (
                (
                (
                (&checked.modules, &checked.opened_for_nothing),
                (&checked.modules, &checked.opened_for_nothing),
                (&checked.modules, &checked.opened_for_nothing),
                (dd.kw, last)
                (earlier.key, earlier.own) = (key.clone(), true);
                (m.decls.iter())
                (p.start(a), p.end(b))
                (rd.kw, last)
                (self.cst.expr_toks(*lhs).0, last)
                (u.leaves(false, false).iter())
                )
                )
                )),
                )),
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ));
                ),
                ),
                ),
                ),
                ),
                );
                );
                );
                );
                );
                );
                );
                );
                *kw,
                ..options(cache, stack)
                ..self.opts(cache)
                ..self.opts(Some(cache))
                ..self.opts(Some(cache))
                .all_decls()
                .collect()
                .collect(),
                .collect(),
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect();
                .collect::<Vec<_>>()
                .copied()
                .count(),
                .decls
                .display()
                .expect("under it")
                .extend(load_floor(&tag, &start, &fresh, &unasked));
                .extend(under_the_flag(&tag, &self.reference, &with));
                .filter(|&&d| marked_pub(d))
                .filter(|d| {
                .filter(|d| {
                .filter(|m| !m.decls.is_empty())
                .filter(|m| m.library == k)
                .filter(|m| m.library.is_none())
                .filter(|s| !s.is_empty())
                .filter(|w| *w != LIB.label)
                .filter(|w| w.by == antt_elab::scope::Led::ByName)
                .filter_map(|&d| match p.cst.decl(p.unmarked(d)) {
                .filter_map(|(_, u)| match &u.tree {
                .filter_map(|d| match p.cst.decl(d) {
                .filter_map(|d| {
                .filter_map(|file| self.project.module_of(file))
                .flat_map(|dd| {
                .flat_map(|dd| {
                .into_iter()
                .iter()
                .iter()
                .map(str::to_string)
                .map(str::trim)
                .map(|d| render_decl(m, d))
                .map(|m| m.name.as_str())
                .map(|m| m.name.as_str())
                .map(|m| m.strip_prefix(&format!("{name}.")).unwrap_or(m).to_string())
                .map(|m| {
                .map(|w| w.module.to_string())
                .map(|w| {
                .map_or(key.clone(), |(_, n)| n.to_string()),
                .push(format!("{tag}module {key} is in the fresh run only"));
                .push(format!("{tag}module {key} is in the warm run only"));
                .skip(i)
                .split_once(':')
                .step_by(4)
                .strip_prefix(from)
                .to_string();
                .unwrap_or_else(|_| panic!("{}: the reference run parsed it", file.display()));
                .unwrap_or_else(|e| panic!("library {name}: {e}"));
                .unwrap_or_else(|e| panic!("library {name}: {e}"));
                .unwrap_or_else(|e| panic!("library {name}: {e}"));
                .unwrap_or_else(|e| panic!("library {name}: {e}"));
                .unwrap_or_else(|e| panic!("{} -> {}: {e}", src.display(), dst.display()));
                .unwrap_or_else(|e| panic!("{} -> {}: {e}", src.display(), dst.display()));
                .unwrap_or_else(|e| panic!("{}: {e}", root.display()));
                // (a `where`-bound function takes no mark: the edit would only stop the file at the parser)
                // (A path walks through modules that its writer does not import, and a child is a module by its parent's word. So where the edit moves the
                // (admitted as laid, so that a file of it is kept: a record's `x` is its projection function)
                // (as laid: the tree, in a folder that the bench copies)
                // (either mark goes first, and not beside the other)
                // (every module of a run has a file but the pseudo-module of the prelude)
                // (nothing but white space between the two)
                // (ordinal among the clauses, body range) of each clause without a where block
                // (the mark stands on no `where`-bound function and on no member of a `mutual` block)
                // `name` brought in as `local`
                // a function type with an explicit first argument …
                // constructor lines as whole-line byte ranges with their written type — only
                // constructors that start their own line
                // drop item i together with the comma that separates it from a neighbor
                // each constructor whose written type begins with an unnamed field, with that field's range
                // for it: so no run is made that elaborates the whole tree once more, and the runs under the flag are held to a run without it.
                // from a copy of the pre-scenario cache)
                // importing that — each fresh (imports into an empty cache) against warm (imports
                // infixl → infixr, infixr → infixl, infix → infixl
                // module's SHAPE, its `mod` lines with their marks, the modules below it in the tree of modules count as edited too. So also where the edited text
                // no longer parses: then its `mod` lines cannot be read.)
                // no site at all: a failure where every kind is known to have one
                // the fields that start their own line, as whole-line byte ranges
                // the name that item k brings
                // the names of its constructors (those declared alone, `c : T`) or fields, in order
                // the pairs of items this kind can take
                // the single-file path: the edited file, a module importing it, a module
                // What the runs are held to: a run under the flag from nothing. Where the run of (i) admitted everything there is no hole and no refusal for the flag to bear on, and that run is taken
                // … defined by exactly one pattern-free clause `f = e`
                40,
                ] {
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                above.insert(edit.file.clone());
                allow_holes,
                antt_elab::session::CheckedFile::Held(
                antt_elab::session::ProjectModules::new(self.project.clone(), from.library);
                antt_elab::session::Verdict::Accepted
                antt_terms::with_large_stack(move |stack| {
                antt_terms::with_large_stack(move |stack| {
                antt_terms::with_large_stack(move |stack| {
                artifact_diff(a, b)
                assert!(
                at += line.len();
                at += line.len();
                b.purpose,
                b.scenario(kinds, *repetition);
                before = fresh.clone();
                blob = v[4].parse().unwrap_or(0);
                block: Option<Vec<DeclId>>,
                body.items.last().map_or(body.kw, |&i| self.decl_toks(i).1),
                body: (usize, usize),
                break;
                c.absorb(compare(&tag, &of_those, &asked, false));
                c.messages.extend(f);
                c.messages.join("\n  - ")
                c.messages.join("\n  - ")
                c.messages.push(format!(
                c.messages.push(format!(
                cache,
                cands.retain(|e| !e.last_resort);
                checked.first_attempt.is_none(),
                checked.first_attempt.is_none(),
                continue;
                continue;
                continue;
                continue;
                copy_dir(&state, &above_cache);
                cst,
                cut_short = " (the chain came back to its first text)".to_string();
                Decl::Def { wh: Some(b), .. } => find(p, &b.items, d),
                Decl::Module { body, .. } => find(p, &body.items, d),
                Decl::Mutual(b) => find(p, &b.items, d),
                Decl::Sig { name, ty, .. } => {
                Decl::Use(u) => Some((d, u)),
                Decl::Use(u) => Some((u, &u.tree)),
                declarations: *declarations,
                declarations: *declarations,
                diffs.len(),
                diffs.len().min(12),
                edits.join("\n"),
                ellipsis(&f.of_holes.join(" | "), 1200),
                ellipsis(&w.of_holes.join(" | "), 1200)
                ellipsis(x, 300),
                ellipsis(y, 300)
                else {
                f.axioms,
                f.names
                f.origin.words(),
                f.origin.words(),
                f.origin.words(),
                f.rests_on,
                f.verdict, f.axioms, w.verdict, w.axioms
                f.verdict.name(),
                failures.extend(f);
                false
                file_checks = targets.len();
                for (file, text) in [
                for (k, _) in p.src[a..b].match_indices('z') {
                for (k, clause) in p.clauses_of(d).into_iter().enumerate() {
                for (key, f) in fresh.iter().filter(|(_, f)| outside(f)) {
                for (path, items) in p.use_groups() {
                for (t, file_before) in &targets {
                for b in &declaring[i + 1..] {
                for c in &dd.cons.items {
                for c in &dd.cons.items {
                for c in drawn {
                for d in p.all_decls() {
                for f in &rd.fields.items {
                for file in &above {
                for g in p.groups() {
                for key in asked.keys().filter(|key| !fresh.contains_key(*key)) {
                for key in before.keys().filter(|key| !fresh.contains_key(*key)) {
                for key in fresh.keys().filter(|key| !before.contains_key(*key)) {
                for round in 1..=2 {
                for round in 1..=3 {
                for t in self.ws.file_targets(&edit.file, &mut rng) {
                for w in firsts.windows(2) {
                for w in tys.windows(2) {
                for y in &defs[i + 1..] {
                format!("(after edit {}) ", i + 1)
                format!("loaded from a file in part ({declarations} declarations admitted)")
                format!("thread {} of {threads}", i + 1),
                h = h.wrapping_mul(0x0100_0000_01b3);
                h ^= u64::from(b);
                held("as laid");
                held("the child has come");
                held("the child has gone");
                if !bare {
                if !explicit {
                if !matches!(g.ctx, Ctx::Top | Ctx::Module) {
                if !matches!(g.ctx, Ctx::Top | Ctx::Module) {
                if !matches!(g.ctx, Ctx::Where)
                if !matches!(p.cst.decl(p.unmarked(g.head)), Decl::Fixity(_)) {
                if !ok {
                if !p.src[b1..a2].trim().is_empty() {
                if !there {
                if antt_elab::session::is_builtin_module(&written) {
                if antt_elab::session::is_builtin_module(module) {
                if at == 0 || p.src[..at].ends_with('\n') {
                if bare {
                if bodies.len() < 2 {
                if f.origin.loaded() {
                if f.origin.loaded() {
                if fields.len() >= 2 {
                if ft != wt {
                if header.contains("mod G") {
                if i == 0 {
                if i == 0 {
                if i > 0 {
                if implicit {
                if items.len() < 2 {
                if kind == Kind::DeclsReordered || comparable() {
                if kind == Kind::ModuleBlockInserted && !matches!(g.ctx, Ctx::Top | Ctx::Module) {
                if let (Some(&(first, ty)), Some(&(_, last_ty))) = (fields.first(), fields.last()) {
                if let Decl::Def { body, .. } = p.cst.decl(d) {
                if let Decl::Sig { name, ty, .. } = p.cst.decl(d) {
                if let Some(antt_elab::cst::Binder::Implicit(tb)) = binders
                if line.contains('⦃') {
                if matches!(p.cst.decl(p.unmarked(d)), Decl::Use(_) | Decl::Mod { .. }) {
                if names.is_empty() {
                if names.is_empty() {
                if names.len() < 2 {
                if p.src[a1..b1] == p.src[a2..b2] {
                if p.text(x) == p.text(y) {
                if pairs.is_empty() {
                if rng.below(2) == 0
                if seen.insert(i.as_path()) {
                if shape(&old) != shape(&read(&edit.file)) {
                if w.contains('+') {
                indent(&diffs.into_iter().take(12).collect::<Vec<_>>().join("\n"))
                last_resort = Some(cands.swap_remove(rng.below(cands.len())));
                let ((a1, b1), (a2, b2)) = (range(w[0].0), range(w[1].0));
                let ((a1, b1), (a2, b2)) = (span(i), span(j));
                let ((k1, (a1, b1)), (k2, (a2, b2))) = (bodies[i], bodies[i + 1]);
                let (_, _, f) = reuse_check(&tag, &before, &of_those, &asked, false);
                let (a, b) = if i + 1 < items.len() {
                let (a, b) = p.decl_toks(d);
                let (a, b) = p.decl_toks(d);
                let (a, b) = p.expr_range(*body);
                let (a, b) = p.expr_range(*body);
                let (a, b) = p.expr_range(result);
                let (bs, be) = (p.start(binder), p.end(binder));
                let (bs, be) = (p.start(binder), p.end(binder));
                let (first, second) = (spellings(w[0].1), spellings(w[1].1));
                let (first, second) = match kind {
                let (first, site) = (p.start(p.decl_toks(g.head).0), p.head_name(g.head));
                let (ft, wt) = (&f.text, &w.text);
                let (i, j) = pairs[rng.below(pairs.len())];
                let (lo, hi, text) = rename_edit(p.src, &sites);
                let (lo, hi, text) = rename_edit(p.src, &sites);
                let (n1, n2) = (names[i], names[i + 1]);
                let (name, levels) = match p.cst.decl(d) {
                let (start, end) = (p.line_start(p.start(a)), p.line_end(p.end(b)));
                let (what, names): (String, Vec<TokIx>) = match p.cst.decl(d) {
                let (written, module) = (line.written, line.module);
                let (x, y) = (&p.src[a1..b1], &p.src[a2..b2]);
                let (x, y) = (w[0], w[1]);
                let [c] = clauses.as_slice() else { continue };
                let [c] = clauses.as_slice() else { continue };
                let [Item::Tuple { elems, .. }] = items.as_slice() else {
                let _ = std::fs::remove_dir_all(&above_cache);
                let _ = std::fs::remove_dir_all(&laid);
                let _ = std::fs::remove_dir_all(&state);
                let _ = std::fs::remove_dir_all(&ws.scratch);
                let _ = write!(out, "\\u{:04x}", c as u32);
                let _ = writeln!(
                let abbrev = matches!(
                let above_cache = self.dir("above");
                let as_claimed = !f.accepted
                let as_laid = ws.run_dir(Some(&cache));
                let asked = self.ws.run_above(&above_cache, &above);
                let bare = matches!(p.cst.expr(*lhs), Expr::Seq(items) if items.len() == 1 && matches!(items[0], Item::Name(t) if p.text(t) == p.text(*name)));
                let bare = matches!(p.cst.expr(*lhs), Expr::Seq(items) if items.len() == 1 && matches!(items[0], Item::Name(t) if p.text(t) == p.text(*name)));
                let binder = names[rng.below(names.len())];
                let binder = names[rng.below(names.len())];
                let bodies: Vec<(usize, (usize, usize))> = p
                let cache = ws.scratch.join("kept");
                let cache0_entries = entries_by_name(&self.reference);
                let changed = match p.text(f.kw) {
                let clauses = p.clauses_of(d);
                let clauses = p.clauses_of(d);
                let comparable = || {
                let cons: Vec<(usize, usize, &str, TokIx)> = dd
                let d = p.fresh("D'oracle");
                let d = p.unmarked(d);
                let Decl::Data(dd) = p.cst.decl(d) else {
                let Decl::Data(dd) = p.cst.decl(d) else {
                let Decl::Data(dd) = p.cst.decl(d) else {
                let Decl::Data(dd) = p.cst.decl(d) else {
                let Decl::Def {
                let Decl::Def { body, .. } = p.cst.decl(d) else {
                let Decl::Def { body, .. } = p.cst.decl(d) else {
                let Decl::Def { lhs, body, .. } = p.cst.decl(*c) else {
                let Decl::Record(rd) = p.cst.decl(d) else {
                let Decl::Record(rd) = p.cst.decl(d) else {
                let Decl::Record(rd) = p.cst.decl(d) else {
                let Decl::Record(rd) = p.cst.decl(d) else {
                let Decl::Ruleset { name, list, .. } = p.cst.decl(d) else {
                let Decl::Sig { name, .. } = p.cst.decl(d) else {
                let Decl::Sig { name, ty, .. } = p.cst.decl(d) else {
                let Decl::Sig { name, ty, .. } = p.cst.decl(d) else {
                let Decl::Sig { name, ty, .. } = p.cst.decl(d) else {
                let Decl::Sig { name, ty, .. } = p.cst.decl(d) else {
                let Decl::Sig { name, ty, .. } = p.cst.decl(d) else {
                let dname = format!("data {}", p.text(dd.name));
                let drawn = match (k, spellings.len()) {
                let dropped = ellipsis(&p.src[span(i).0..span(i).1], 40);
                let explicit = match p.cst.expr(*ty) {
                let Expr::Lam { binders, .. } = p.cst.expr(*body) else {
                let Expr::Pi { binders, .. } = p.cst.expr(*ty) else {
                let Expr::Pi { binders, .. } = p.cst.expr(*ty) else {
                let Expr::Seq(items) = p.cst.expr(*list) else {
                let fields: Vec<(TokIx, antt_elab::cst::ExprId)> = rd
                let fields: Vec<(usize, usize, TokIx)> = (rd.fields.items.iter())
                let file = ws.rel(&e.file);
                let firsts: Vec<(TokIx, (usize, usize))> = (dd.cons.items.iter())
                let fresh = from_nothing.as_ref().unwrap_or(&fresh);
                let from_nothing = (!fresh.values().all(|m| m.accepted)).then(|| {
                let i = rng.below(bodies.len() - 1);
                let i = rng.below(elems.len());
                let i = rng.below(items.len());
                let i = rng.below(names.len() - 1);
                let indent = p.indent_of(p.decl_toks(g.head).0);
                let indent = p.indent_of(p.decl_toks(g.head).0);
                let item = |name: TokIx, local: &str| {
                let items: Vec<&UseTree> = items.iter().map(|i| line.item(*i)).collect();
                let l = p.fresh("ℓ'oracle");
                let laid = scratch("kids-laid");
                let last = (rd.fields.items.last())
                let last = dd.cons.items.last().map_or(dd.cons.kw, |c| match c {
                let last = match wh {
                let lines = format!("{} ↔ {}", p.head_name(w[0].0), p.head_name(w[1].0));
                let local = |k: usize| match items[k] {
                let m = |child: &str| {
                let mut above: BTreeSet<PathBuf> = (self.ws.reach(&edit.file).into_iter())
                let mut held = |what: &str| {
                let mut result = *ty;
                let mut sites: Vec<(usize, usize, String)> = bound_by(resolutions(), bs, be)
                let mut sites: Vec<(usize, usize, String)> = bound_by(resolutions(), bs, be)
                let mut step = 0;
                let name = p.head_name(g.head);
                let named_below = |n: &str| {
                let names: Vec<TokIx> = binders
                let names: Vec<TokIx> = binders
                let new = p.fresh(&old);
                let new = p.fresh(&old);
                let occurrences = sites.len() - 1;
                let of_one_left_out = (d.strip_suffix(": fresh only"))
                let of_those: RunSnap = (fresh.iter())
                let ok = !self.tree.every_kind_has_a_site
                let old = p.text(binder).to_string();
                let old = p.text(binder).to_string();
                let outside =
                let pairs: Vec<(usize, usize)> = (0..items.len())
                let range = |k: usize| p.expr_range(elems[k]);
                let reader = |header: &str, m: &str| match body.is_empty() {
                let set = p.text(*name);
                let shape = |src: &str| {
                let shared = first.intersection(&second).next();
                let site = format!(
                let site = text.lines().next().unwrap_or("").to_string();
                let Some(&(_, c)) = endo.iter().find(|(t, _)| *t == &p.src[a..b]) else {
                let span =
                let span = |k: usize| {
                let src = ws.scratch.join(OUTSIDE).join("src");
                let t = p.text(dd.name);
                let tag = format!("{step}{ABOVE}{UNASKED}");
                let target = (module.ok())
                let text = format!(
                let text = format!("{}{}{}", &p.src[a2..b2], &p.src[b1..a2], &p.src[a1..b1]);
                let text = if kind == Kind::DeclInserted {
                let text = if kind == Kind::PubDeclInserted {
                let text = |k: usize| &p.src[range(k).0..range(k).1];
                let there = tree.outside.is_none() || project.libraries[k].src().expect("a library of files").is_dir();
                let tree: &'static Tree = Box::leak(Box::new(Tree {
                let tys: Vec<(TokIx, (usize, usize))> = (rd.fields.items.iter())
                let ws = Ws::new(tree, stack);
                let x = p.fresh("x'oracle");
                m.name
                m.rests_on.clone(),
                m.verdict(),
                match (line.strip_prefix(TEXT_TO_ADD), &mut run) {
                match file_of.get(module.as_str()) {
                match kind {
                match kind {
                match levels {
                match p.cst.decl(d) {
                match p.cst.decl(d) {
                match p.cst.decl(g.head) {
                match p.cst.decl(g.head) {
                match p.cst.decl(p.unmarked(d)) {
                match rng.below(3) {
                match target {
                msgs.extend(internal::in_notes(key, &d.name, &d.notes, &d.noted));
                msgs.push(format!(
                n,
                name,
                name,
                name,
                name: TokIx,
                Named::Backward => {
                Named::LatestFirst => {
                None => "it did not exist before the edit".to_string(),
                None => antt_elab::artifact::NotedDecl::of(&m.decls),
                None => c.messages.push(format!(
                None => msgs.push(format!(
                None => panic!("{}: in no library of the project", path.display()),
                None => {
                Origin::Elaborated(format!("the cache could not be written: {why}"))
                out.insert(m.name.clone(), a.clone()).is_none(),
                out.push((*path, items));
                out.push(cands[rng.below(cands.len())].to_path_buf());
                out.push(d);
                out.push(Edit {
                out.push(mk(
                out.push(mk(
                out.push(mk(
                out.push(mk(
                out.push(mk(
                out.push(mk(
                out.push(mk(
                out.push(mk(
                out.push(mk(
                out.push(mk(
                out.push(mk(0, p.src.len(), braces(p.src), "the whole file".into()));
                out.push(mk(p.start(f.kw), p.end(f.kw), changed.into(), site));
                out.push(mk(start, at, text, site));
                p.display()
                panic!(
                panic!("ANTT_ORACLE_KINDS: no kind `{w}` (known: {known}; a chain is k1+k2 or k1+k2#repetition)")
                put(
                put(&laid.join(antt_elab::project::PROJECT_FILE), PROJECT);
                put(&src.join("M.antt"), &m(""));
                put(&src.join("M.antt"), &m(&format!("pub mod {k}\n")));
                record_info: true,
                return (
                return Some(cands.swap_remove(rng.below(cands.len())));
                return Some(items);
                return;
                rows.extend(r);
                seed,
                self.files.insert(
                self.rows.push(Row::empty(
                self.src[self.expr_range(*lhs).0..self.expr_range(*lhs).1].trim(),
                self.stack,
                self.text(f.kw),
                self.tree.label
                self.ws.restore();
                session_wanted,
                session_wanted: false,
                session_wanted: true,
                shard
                share(i),
                singles[rng.below(singles.len())],
                singles[rng.below(singles.len())],
                sites.dedup();
                sites.dedup();
                sites.push((bs, be, new.clone()));
                sites.push((bs, be, new.clone()));
                sites.sort();
                sites.sort();
                Some((_, _, notes)) => notes.to_vec(),
                Some((_, _, notes)) => notes.to_vec(),
                Some(_) => msgs.push(format!("module {key}'s cache entry is not an artifact")),
                Some(_) => {}
                Some(a) if is_artifact(a) && a.starts_with(b"--@ ") => {}
                Some(b) => format!(
                Some(b) if text_changed => format!(
                Some(cache),
                Some(cache),
                Some(m) => m,
                Some(wa)
                src: &src,
                start = entries_by_name(&warm);
                std::fs::remove_file(src.join(childs_file)).expect("it is there");
                std::thread::Builder::new()
                String::new()
                swapped > 0,
                table.get_or_init(|| {
                there
                toks,
                tree.label,
                w.axioms
                w.origin.words(),
                w.origin.words(),
                w.origin.words(),
                w.origin.words(),
                w.rests_on
                w.verdict.name(),
                warm[key].origin.words()
                while let Decl::Marked { mark, inner, .. } = p.cst.decl(d) {
                while let Expr::Arrow { cod, .. } | Expr::Pi { cod, .. } = p.cst.expr(result) {
                work.extend(items.iter().rev().map(|item| (line, *item)));
                write(p, &f.original);
                written_type: &'s str,
                {
                {
                {
                {
                | Kind::HeldTextAdded
                | Kind::OpenNamesCrossed
                | Kind::SameSpelledLeavesSwapped
                | Kind::SetMemberDropped
                | Kind::SetMembersSwapped
                | Kind::SetMemberTurned
                | Kind::UseAliasesSwapped
                | Kind::UseLineAdded
                |c: Option<char>| !c.is_some_and(|c| c.is_alphanumeric() || "_'-".contains(c));
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } = p.cst.decl(*c)
                } else if !as_claimed {
                } else if !f.accepted || f.decls != *declarations + f.axioms.len() {
                } else if f.noted_of_the_admitted != w.noted {
                } else {
                } else {
                } else {
                } else {
                } else {
                })
                })
                })
                })
                })
                })
                })
                })
                })
                })
                })
                })
                })
                })
                }));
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
                };
                };
                };
                };
                };
            !(head.written.iter().flat_map(|it| &it.1)).any(|it| it.is_out_of_reach())
            !libs.is_empty(),
            "  auxiliary {} ({}) : {} = {}",
            "  depends on unadmitted: {}",
            "(\"fresh\" = a run with no cache, \"warm\" = the reference run into an empty one) ",
            "decl {} kind={} span={}..{} signature={} status={}{}\n",
            "edits behind a broken proof in {} (seed {seed})",
            "file",
            "INCREMENTAL-ORACLE: {} failure(s):\n\n{}\n",
            "incremental_oracle_lib".to_string()
            "PREMISE: {tree}: after none of {} scenarios did the run with session_wanted false leave a module unopened, so that run tested nothing of the road for unopened files",
            "the {} one has no header lines at all",
            "two modules keyed {key} in one run"
            "{:<9} {:<46} {:<40} {:<36} {:<30} {:>7} {:>8} {:>8} {:>7} {:>5} {:>6} {:>6}  {}",
            "{edits} edit(s) of {kinds} kind(s) in {files} module file(s), {rejected} of them not accepted"
            "{tag}module {key} is in the run over the cache only"
            "{} [{label}] — re-run: ANTT_ORACLE_SEED={} ANTT_ORACLE_KINDS={spec} {n}cargo test --test incremental_oracle -- --nocapture {test}",
            "{} in {rel} ({}): bytes {}..{} replaced\n--- old\n{}\n--- new\n{}\n---",
            "{} is a symbolic link inside the tree: name its folder in ANTT_ORACLE_SKIP, or copy the tree without links",
            "{} vs {} header lines; the first extra one: {}",
            "{}: no library with sources in the tree",
            && (first || self.then_drawn.is_none())
            && a != b
            && serves_its_module(a)
            && serves_its_module(b)
            &b.reference,
            &checked.globals,
            &checked.table,
            &format!("{UNDONE}{UNASKED}"),
            &la[lb.len()]
            &lb[la.len()]
            &mut snap,
            &off,
            &old_src[self.start..self.end],
            &self.reference,
            &unasked,
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            (&modules, &checked.opened_for_nothing),
            (b.rows, b.failures)
            (nchanged, elaborated) = (ch, el);
            (singles, chains)
            (Some((edit, _)), Some(true)) => **file == edit.file,
            (w.join()).expect("a worker of this test panicked; its message is above");
            )
            )
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ),
            ),
            ),
            ),
            ),
            ),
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
            ..Row::empty(tree.label, "(no edit)".into(), "-".into(), ok)
            .chars()
            .check_order()
            .check_order()
            .check_order()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .copied()
            .display()
            .extend(under_the_flag(&tag, &b.reference, &flagged));
            .filter(edited)
            .filter(|&k| canon(project.libraries[k].src().expect("a library of files")).starts_with(canon(&root)))
            .filter(|&k| tree.only.is_none_or(|name| project.libraries[k].name == name))
            .filter(|&k| {
            .filter(|it| d.noted.is_empty() && it.span == d.span);
            .filter(|k| self.libs.contains(k))
            .filter(|k| self.libs.contains(k))
            .filter(|k| self.libs.contains(k))
            .filter(|p| !direct.contains(p) && own(p))
            .filter(|r| r.tree == tree)
            .filter(|w| w[0].end <= w[1].start && self.src[w[0].end..w[1].start].trim().is_empty())
            .filter_map(|&d| match self.cst.decl(self.unmarked(d)) {
            .filter_map(|&d| match self.cst.decl(self.unmarked(d)) {
            .filter_map(|m| Some((m.name.as_str(), m.path.as_ref()?)))
            .find('\n')
            .find(|k| k.name() == w.trim())
            .find(|m| modules.contains(m))
            .flat_map(|path| self.reach(path))
            .get(*key)
            .insert(key, hashes);
            .into_iter()
            .into_iter()
            .into_iter()
            .is_some_and(|m| m.text.contains(spelling))
            .iter()
            .iter()
            .iter()
            .iter()
            .map(PathBuf::as_path)
            .map(|c| if c == '\t' { '\t' } else { ' ' })
            .map(|l| String::from_utf8_lossy(l).into_owned())
            .map(|w| (w[0], w[1]))
            .map_or(bytes.len(), |i| pos + i + 1);
            .map_or(self.src.len(), |i| at + i + 1)
            .or_default()
            .parse()
            .position(|&b| b == b'\n')
            .project
            .project
            .project
            .skip(1)
            .skip_while(|&&i| i != sig)
            .take_while(|&&i| matches!(self.cst.decl(i), Decl::Def { .. }))
            .take_while(|l| l.starts_with(b"--@ "))
            .to_string()
            .unwrap_or("");
            .unwrap_or(p)
            .unwrap_or_else(|_| panic!("{name} is not set (see outside_tree's doc comment)"));
            .unwrap_or_else(|_| panic!("{name}={s}: not a non-negative integer")),
            .unwrap_or_else(|| {
            // "--@ reads complete <count> <bytes> <home>": the blob's length, to cut it off the end
            // (a chain whose later kind then finds no site ends here too, unknowingly: its
            // (a check that starts over asks for the session, so this run would be [`Ws::run_dir`]'s over again, in silence)
            // (a line goes with its marks)
            // (a tree of several libraries that depend on one another has a module in two sessions: not a shape
            // (Back at the first text, a single-file leg, whose cache has not seen the first edit, rightly loads what the leg holds to have changed with the last.)
            // (Each module is named without the library's prefix, as the library's own modules import it. The library's top module is named by the
            // (each run of marked lines is one edit)
            // (every spelling at the first group, so that a run over every edit meets each; one drawn at each other group)
            // (i) fresh; (iii) unasked over a copy of the state; (ii) warm over the state, which it updates for the next edit
            // (in a folder of its own: the caches of a bench lie beside it in `scratch`)
            // (named as in [`Ws::run_dir_named`])
            // (new to what the file reaches, not to the tree)
            // (the recording session's library tag differs by session too, so the line is dropped)
            // (v) above. (After a chain's first edit alone: who imports whom was learned from the tree as it was copied.)
            // (vi) the record. (Its cache sees every edit of a chain.)
            // (vii) the record under `--allow-holes`. (Its cache sees every edit of a chain.)
            // (which modules the library has, their usual order and their imports: asked of a run that writes nothing)
            // a file an earlier edit of the chain broke syntactically has no sites
            // a library of the tree that another one depends on has its modules in both sessions
            // declaration the very row that the warm run has, word for word, with its places and steps. A row that the warm run lacks would read as admitted.
            // library's name.)
            // Of a module that was taken from a file in part the fresh run must say what the file claims: not admitted whole; that many declarations admitted; and of every other
            // single-file checks are skipped, its comparisons so far stand)
            // single-file session's own baseline)
            // that a bench can hold)
            // the file's own constructors `c : T → T`, as (T, c)
            // the lists that this kind takes: what the table calls each, and its items, each the token that says
            // the single-file targets of the last edit, and each one's report BEFORE it (a
            // the spellings of the constructors of the file's `pub` data types, which stand at the top level
            // the spellings of the file's own constructors
            // the spellings that a line brings in
            // the written type and the name of a group that is a definition
            // what is brought (a leaf's path, a field's name) and its alias
            /// An `f : T` defined by one bare `f = e`.
            ] {
            ];
            ];
            _ => d,
            _ => true,
            a.name, a.what, a.ty, a.body
            accepted: matches!(
            accepted: true,
            add_session(
            add_session(
            add_session(
            all.push((pair, i));
            amiss: (m.decls.iter())
            amiss: Vec::new(),
            antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE))
            artifact: cache.and_then(|c| artifact_of(c, m)),
            artifact: None,
            asked_for: true,
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            axioms: antt_elab::session::axioms_of(std::slice::from_ref(m)),
            axioms: Vec::new(),
            b.failures.push(format!(
            began_from.entry(edit.file.clone()).or_insert(old.clone());
            break;
            bytes: 0,
            bytes: c.bytes,
            bytes: c.bytes,
            c => out.push(c),
            c if (c as u32) < 0x20 => {
            c.absorb(compare(&step, &fresh, &warm, false));
            c.absorb(compare(&tag, &fresh, &unasked, false));
            c.absorb(compare(&tag, &self.reference, &with, false));
            c.items += diffs.len();
            c.messages
            c.messages
            c.messages
            c.messages
            c.messages.extend(f);
            c.messages.extend(f);
            c.messages.extend(load_floor(&step, &start, &fresh, &warm));
            c.messages.push(format!(
            c.messages.push(format!(
            c.messages.push(format!(
            c.messages.push(format!(
            c.messages.push(format!(
            cache,
            cache0,
            cache_with_record: PathBuf::new(),
            caught: checked.caught,
            caught: internal::in_caught(&m.name, &m.caught),
            caught: Vec::new(),
            cell(&r.kind, 46),
            cell(&r.module, 40),
            cell(&r.outcome, 30),
            cell(&r.site, 36),
            changed: 0,
            changed: nchanged,
            changed: nchanged,
            checked_file: antt_elab::session::CheckedFile::NotFound,
            checked_file_at: None,
            continue;
            continue;
            continue;
            continue;
            continue;
            copy_dir(&here().join(c), &scratch.join(c));
            copy_dir(&src, &dst);
            copy_dir(&state, &unasked_cache);
            copy_dir_without(&src, &dst, skip, false);
            copy_dir_without(Path::new(from), &scratch.join(OUTSIDE), &skip, true);
            d = *inner;
            d.depends_on_unadmitted.join(", ")
            d.kind.name(),
            d.name,
            d.signature.name(),
            d.span.end,
            d.span.start,
            d.status.name(),
            Decl::Bundle { kw, last, .. } => (*kw, *last),
            Decl::Bundle { name, .. } => format!("unfolding {}", self.text(*name)),
            Decl::Data(dd) => format!("data {}", self.text(dd.name)),
            Decl::Data(dd) => {
            Decl::Def { lhs, .. } => ellipsis(
            Decl::Def { lhs, body, wh, .. } => {
            Decl::Fixity(f) => (f.kw, *f.names.last().unwrap_or(&f.level)),
            Decl::Fixity(f) => format!(
            Decl::Marked { .. } => unreachable!(),
            Decl::Marked { inner, .. } => self.unmarked(*inner),
            Decl::Marked { kw, inner, .. } => (*kw, self.decl_toks(*inner).1),
            Decl::Mod { kw, name } => (*kw, *name),
            Decl::Mod { name, .. } => format!("mod {}", self.text(*name)),
            Decl::Module { .. } => "mod _".into(),
            Decl::Module { kw, body, .. } => (
            Decl::Mutual(_) => "mutual".into(),
            Decl::Mutual(b) => (b.kw, b.items.last().map_or(b.kw, |&i| self.decl_toks(i).1)),
            Decl::Open(_) => "open".into(),
            Decl::Open(o) => (o.kw, o.using.close),
            Decl::Record(rd) => format!("record {}", self.text(rd.name)),
            Decl::Record(rd) => {
            Decl::Ruleset { kw, list, .. } => (*kw, self.cst.expr_toks(*list).1),
            Decl::Ruleset { name, .. } => format!("ruleset {}", self.text(*name)),
            Decl::Sig { name, .. } => self.text(*name).to_string(),
            Decl::Sig { name, ty, .. } => (*name, self.cst.expr_toks(*ty).1),
            Decl::Unfolding { .. } => "unfolding".into(),
            Decl::Unfolding { kw, names } => (*kw, *names.last().unwrap_or(kw)),
            Decl::Use(u) => format!("use {}", self.text(first_path(&u.tree))),
            Decl::Use(u) => u.span_tokens(),
            decls: 0,
            decls: checked.decls,
            decls: m.decls.len(),
            diffs.retain(|d| {
            dir: dir.to_path_buf(),
            edits += found.len();
            edits.push(edit.describe(&self.ws.rel(&edit.file), &old));
            elaborated,
            elaborated,
            elaborated: 0,
            ellipsis(extra, 300)
            Err(p) => panics.push(p),
            failures.join("\n\n")
            failures.len(),
            failures: Vec::new(),
            false,
            false,
            file: antt_elab::scope::FileId(0),
            file_checks,
            file_checks: 0,
            file_written: false,
            files.swap(i, rng.below(i + 1));
            files: BTreeMap::new(),
            files_under(&path, from, found);
            for &d in &p.cst.file {
            for &d in ids {
            for &d in ids {
            for (at, _) in p.src.match_indices(A_LINE_TO_ADD) {
            for (g1, g2) in p.group_pairs() {
            for (i, a) in declaring.iter().enumerate() {
            for (i, x) in defs.iter().enumerate() {
            for (k, g) in (p.groups().into_iter().filter(|g| matches!(g.ctx, Ctx::Top))).enumerate()
            for (kinds, repetition) in &scenarios {
            for (line, items) in lists {
            for (path, items) in p.use_groups() {
            for (scene, header, body) in [
            for _ in 0..env_usize("ANTT_ORACLE_THREADS", 16).min(own.len()) {
            for b in w.bytes().chain([0xff]) {
            for d in &m.noted {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for d in p.all_decls() {
            for e in found {
            for f in fixities {
            for g in p.groups() {
            for g in p.groups() {
            for g in p.groups() {
            for g in p.groups() {
            for g in p.groups() {
            for g in p.groups() {
            for g in p.groups().into_iter().filter(|g| matches!(g.ctx, Ctx::Top)) {
            for i in self.importers.get(p).into_iter().flatten() {
            for line in lines {
            for line in p.src.split_inclusive('\n') {
            for line in p.src.split_inclusive('\n') {
            for module in &reference[&f.key].led_into {
            for w in aliases.windows(2) {
            for w in lines.windows(2) {
            for w in list.split(',') {
            forced: None,
            format!(
            format!("{label}#{repetition}")
            format!("{tag}module {key} is report {b} of its session, and report {a} where the run does not use the record")
            format!("{test}  # failing edit {} of its kind", repetition + 1)
            found.insert(name, std::fs::read(&path).expect("a file"));
            fresh_last = Some(fresh);
            group_records: Vec::new(),
            handles: Vec::new(),
            header_warnings: checked.header_warnings,
            if !cands.is_empty() {
            if !spellings.is_empty() {
            if began_from.get(&edit.file) == Some(&new) {
            if cands.iter().any(|e| !e.last_resort) {
            if d.assumed { " assumed" } else { "" }
            if i == 0 {
            if items.contains(&d) {
            if kind != Kind::OpenNamesCrossed {
            if la.is_empty() { "fresh" } else { "warm" }
            if last {
            if last {
            if last_resort.is_none() && !cands.is_empty() {
            if let Some((start, text)) = run {
            if let UseTree::Group { path, items, .. } = tree {
            if m.name != "<prelude>" && !m.origin.loaded() {
            if m.name != "<prelude>" && !m.unopened {
            if m.name == "<prelude>" {
            if m.origin != Origin::Elaborated("cached".into()) {
            if m.own {
            if matches!(kind, Kind::OpenNamesCrossed | Kind::ItemsSwapped) {
            if matches!(mark, Mark::Pub) {
            if out.len() > 1 {
            if r.ok { "ok" } else { "FAIL" }
            if read(p) != f.original {
            if roots.is_empty() {
            if v.len() >= 5 && v[2] == "complete" {
            importers: BTreeMap::new(),
            INCR.label
            internal::none_in(path, checked).resolutions
            items.iter().find_map(|&i| match p.cst.decl(i) {
            items: 0,
            items: c.items,
            items: c.items,
            items: items.remove(&m.name).unwrap_or_default(),
            items: rest,
            key = self.ws.files[&edit.file].key.clone();
            kind,
            kind: format!("{label}{cut_short}"),
            Kind::AbbreviationToggled => "abbreviation-toggled",
            Kind::AlphaRenamed => "alpha-renamed",
            Kind::AlphaRenamed | Kind::ImplicitRenamed | Kind::LamBinderRenamed
            Kind::BodiesSwapped => "bodies-swapped",
            Kind::BodyEta => "body-eta",
            Kind::BodyHole => "body-hole",
            Kind::BodyParens => "body-parens",
            Kind::BodyRetyped => "body-retyped",
            Kind::BodyWrapped => "body-wrapped",
            Kind::BracketsBecomeBraces => "brackets-become-braces",
            Kind::ClausesSwapped => "clauses-swapped",
            Kind::Comment => "comment",
            Kind::ComparableDefsReordered => "comparable-defs-reordered",
            Kind::ConstructorAdded => "constructor-added",
            Kind::ConstructorFieldDoubled => "constructor-field-doubled",
            Kind::ConstructorFieldsSwapped => "constructor-fields-swapped",
            Kind::ConstructorFieldTypesCrossed => "constructor-field-types-crossed",
            Kind::ConstructorImplicitMadeExplicit
            Kind::ConstructorImplicitMadeExplicit => "constructor-implicit-made-explicit",
            Kind::ConstructorNamesSwapped => "constructor-names-swapped",
            Kind::ConstructorRemoved => "constructor-removed",
            Kind::ConstructorsReordered => "constructors-reordered",
            Kind::DeclInserted => "decl-inserted",
            Kind::DeclRemoved => "decl-removed",
            Kind::DeclsReordered => "decls-reordered",
            Kind::FieldAdded => "field-added",
            Kind::FieldNamesSwapped => "field-names-swapped",
            Kind::FieldPubToggled => "field-pub-toggled",
            Kind::FieldRemoved => "field-removed",
            Kind::FieldTypesSwapped => "field-types-swapped",
            Kind::FixityChanged => "fixity-changed",
            Kind::HeaderPubToggled => "header-pub-toggled",
            Kind::HeldTextAdded => "held-text-added",
            Kind::ImplicitMadeExplicit => "implicit-made-explicit",
            Kind::ImplicitRenamed => "implicit-renamed",
            Kind::InstanceToggled => "instance-toggled",
            Kind::ItemsSwapped => "items-swapped",
            Kind::LamBinderRenamed => "lam-binder-renamed",
            Kind::LevelParamAdded => "level-param-added",
            Kind::ModuleBlockInserted => "module-block-inserted",
            Kind::OpenNamesCrossed => "open-names-crossed",
            Kind::PatternToggled => "pattern-toggled",
            Kind::PubDeclInserted => "pub-decl-inserted",
            Kind::PubOperatorInserted => "pub-operator-inserted",
            Kind::PubSameSpelledDataInserted => "pub-same-spelled-data-inserted",
            Kind::PubToggled => "pub-toggled",
            Kind::SameSpelledDataInserted => "same-spelled-data-inserted",
            Kind::SameSpelledLeavesSwapped => "same-spelled-leaves-swapped",
            Kind::SetMemberDropped => "set-member-dropped",
            Kind::SetMembersSwapped => "set-members-swapped",
            Kind::SetMemberTurned => "set-member-turned",
            Kind::TypeChanged => "type-changed",
            Kind::UseAliasesSwapped => "use-aliases-swapped",
            Kind::UseItemDropped => "use-item-dropped",
            Kind::UseLineAdded => "use-line-added",
            Kind::UseLinesSwapped => "use-lines-swapped",
            Kind::UseNamesCrossed => "use-names-crossed",
            Kind::ValueTurned => "value-turned",
            kinds += usize::from(!found.is_empty());
            la.len(),
            label.clone()
            lb.len(),
            led_into: (m.walked.iter())
            led_into: Vec::new(),
            let (_, _, f) = reuse_check(&tag, &before, &fresh, &unasked, false);
            let (a, _) = self.decl_toks(g.head);
            let (at, kind, words) = (note.at, note.kind.key(), note.words());
            let (ch, el, f) = reuse_check(&step, &before, &fresh, &warm, false);
            let (mut singles, mut chains) = (Vec::new(), Vec::new());
            let (toks, cst) = antt_elab::parse_file(&f.original, self.stack).unwrap_or_else(|e| {
            let (toks, cst) = antt_elab::parse_file(src, self.stack)
            let _ = std::fs::remove_dir_all(&b.ws.scratch);
            let _ = std::fs::remove_dir_all(&fresh_cache);
            let _ = std::fs::remove_dir_all(&unasked_cache);
            let _ = writeln!(s, "  depends on axioms: {}", d.depends_on_axioms.join(", "));
            let _ = writeln!(s, "  error: {}", e.render(&m.src));
            let _ = writeln!(s, "  goal: {line}");
            let _ = writeln!(s, "  goal: {}", goal_text(g));
            let _ = writeln!(s, "  note at {}..{} ({kind}): {words}", at.start, at.end);
            let _ = writeln!(s, "  obligation: {line}");
            let _ = writeln!(s, "  obligation: {}", obligation_text(o));
            let aliases: Vec<TokIx> = (p.use_lines().into_iter())
            let alone =
            let body = g.body_hash(id).expect("held");
            let braces = |text: &str| text.replace('⦃', "{").replace('⦄', "}");
            let checked = antt_elab::session::check_modules(&roots, &mut resolve, opts)
            let checked = antt_elab::session::check_modules(&roots, &mut resolve, opts)
            let checked = antt_elab::session::check_path(path, &self.original, opts);
            let checked: LibraryChecked = antt_elab::session::check_library(&self.project, k, opts)
            let d = p.fresh("D'oracle");
            let declaring: Vec<&str> = (usual.modules.iter())
            let definition = |g: Group| match p.cst.decl(p.unmarked(g.head)) {
            let f = p.fresh("fresh'oracle");
            let f = p.fresh("fresh'oracle");
            let found = ws.every_edit(kind, &mut rng, Some(&cache));
            let fresh = self.ws.run_dir(Some(&fresh_cache));
            let fresh_cache = self.dir("fresh");
            let from = match self.project.module_of(path) {
            let how = match before.get(key) {
            let implicit = kind == Kind::ImplicitRenamed;
            let instance = matches!(kind, Kind::InstanceToggled);
            let items: Vec<DeclId> = ids.iter().map(|&i| p.unmarked(i)).collect();
            let last = i + 1 == kinds.len();
            let left_out: Vec<String> = (diffs.iter())
            let lines = antt_elab::session::named_by_the_use_lines(
            let lines = p.use_lines();
            let marked_pub = |mut d: DeclId| {
            let mut at = 0;
            let mut at = 0;
            let mut b = Bench::new(tree, purpose, seed, n, stack);
            let mut cands = candidates(kind, &p, file, rng, &resolutions);
            let mut defs: Vec<Bare<'_>> = Vec::new();
            let mut endo: Vec<(&str, &str)> = Vec::new();
            let mut fixities = Vec::new();
            let mut lists: Vec<(String, Items)> = Vec::new();
            let mut mine: Vec<Group> = Vec::new();
            let mut modules =
            let mut resolve = antt_elab::session::ProjectModules::new(self.project.clone(), k);
            let mut resolve = antt_elab::session::ProjectModules::new(self.project.clone(), k);
            let mut rng = Rng::for_scenario(seed, &[tree.label, kind.name(), "every"]);
            let mut run: Option<(usize, String)> = None;
            let mut targets: Vec<(PathBuf, RunSnap)> = Vec::new();
            let name = &self.project.libraries[k].name;
            let name = &self.project.libraries[k].name;
            let name = &self.project.libraries[k].name;
            let name = path
            let named: Vec<&str> = match how {
            let new = edit.apply(&old);
            let Ok((toks, cst)) = antt_elab::parse_file(&src, self.ws.stack) else {
            let old = read(&edit.file);
            let opts = CheckOptions {
            let opts = CheckOptions {
            let opts = CheckOptions {
            let opts = CheckOptions {
            let own: Vec<&str> = (usual.modules.iter())
            let p = Parsed {
            let p = Parsed { src, toks, cst };
            let pair = vec![
            let place = |c: &LibraryChecked, m: &str| c.modules.iter().position(|x| x.name == m);
            let purpose = format!(
            let purpose = format!("thread {} of {threads}", i + 1);
            let range = |d: DeclId| {
            let resolutions = || -> &[Resolution] {
            let resolutions = || f.resolutions(file, cache, self.stack);
            let roots: Vec<String> = (files.iter())
            let roots: Vec<String> = (named.iter())
            let share = all.iter().skip(i).step_by(threads).cloned().collect();
            let singles = singles.clone();
            let skip = std::env::var("ANTT_ORACLE_SKIP").unwrap_or_default();
            let skip: Vec<String> = (skip.split(',').map(str::trim))
            let Some(earlier) = self.files.get_mut(p) else {
            let Some(edit) = self.pick_edit(kind, &mut rng, i == 0) else {
            let Some(p) = &m.path else { continue };
            let spellings = |u: &UseDecl| -> BTreeSet<&str> {
            let spellings: Vec<&str> = (p.cst.file.iter())
            let spellings: Vec<&str> = p
            let src = &f.original;
            let src = read(file);
            let step = if kinds.len() > 1 {
            let table = std::cell::OnceCell::new();
            let tag = format!("{step}{UNASKED}");
            let tag = format!("{UNDONE}{FLAGGED}{UNASKED}");
            let tag = format!("{UNDONE}{RECORD}{UNASKED}");
            let theirs = scenarios(&LIB, &shard, &[], 0, n, seed);
            let unasked = self.ws.run_dir_unasked(&unasked_cache);
            let unasked_cache = self.dir("unasked");
            let usual = antt_elab::session::check_library(&self.project, k, self.opts(None))
            let warm = self.ws.run_dir(Some(&state));
            let with = self.ws.run_dir_unasked(&record_cache);
            let with = self.ws.run_dir_with_holes(&flag_cache, false);
            let with_it = [
            let word = if instance { "instance " } else { "pattern " };
            library: None,
            libs,
            limit_felt: None,
            list.split(',')
            match &m.artifact {
            match &w.artifact {
            messages.push(format!("{tag}module {key} CHANGED with the edit, yet the warm run LOADED it from the cache unchanged — {how}"));
            module,
            module: key
            ModuleOrigin::Artifact { declarations, .. } => Origin::Loaded {
            ModuleOrigin::ArtifactInPart { declarations, .. } => Origin::LoadedInPart {
            ModuleOrigin::Source => Origin::Elaborated("nothing written".into()),
            ModuleOrigin::SourceCached => Origin::Elaborated("cached".into()),
            ModuleOrigin::SourceCachedInPart => Origin::Elaborated("cached in part".into()),
            ModuleOrigin::SourceOnly(why) => Origin::Elaborated(format!("source-only: {why}")),
            ModuleOrigin::SourceUnwritten(why) => {
            modules,
            modules: 0,
            modules: count_modules(&fresh),
            msgs.extend(m.caught.iter().cloned());
            n,
            n.push('\'');
            name: "<prelude>".into(),
            name: checked.module.clone().unwrap_or_else(|| "<file>".into()),
            name: m.name.clone(),
            None => "(no such module now)".into(),
            None => (true, true),
            None => format!("ANTT_ORACLE_N={} ", self.n.max(repetition + 1)),
            None => out.push(format!("{k}: fresh only")),
            None => scratch.join(tree.root),
            None if cone_grew => continue,
            not_accepted: checked.not_accepted,
            not_admitted: 0,
            not_admitted: m
            noted: match m.origin.taken_from_its_file() {
            noted: Vec::new(),
            noted_of_the_admitted: match m.origin.taken_from_its_file() {
            noted_of_the_admitted: Vec::new(),
            of_holes: told_of_holes(m),
            of_holes: Vec::new(),
            of_the_tree.iter().any(|r| r.unopened > 0),
            of_the_tree.len()
            Ok((r, f)) => {
            ok,
            ok,
            origin: ModuleOrigin::Source,
            origin: Origin::Elaborated("nothing written".into()),
            origin: Origin::of(m),
            Origin::Elaborated(_) => {
            Origin::Elaborated(how) => format!("elaborated ({how})"),
            Origin::Loaded { declarations } => format!("loaded ({declarations} declarations)"),
            Origin::Loaded { declarations, .. } => {
            Origin::LoadedInPart { declarations } => {
            Origin::LoadedInPart { declarations } => {
            out.extend(candidates(kind, &p, file, rng, &resolutions));
            out.extend(mine);
            out.extend_from_slice(line);
            out.insert(format!("body {}", d.name), format!("{body:?}"));
            out.push(edited.to_path_buf());
            out.push(format!(
            out.push(format!(
            out.push(format!(
            out.push(format!(
            out.push(format!("{k}: {other} only"));
            out.push(format!("{tag}module {key} is in the fresh run only"));
            outcome,
            outcome: "-".into(),
            over_a_file_in_part: false,
            own.iter().filter(|f| !reference[&f.key].accepted).count(),
            own.len(),
            own: false,
            own: m.library.is_none(),
            path: m.path.clone(),
            path: None,
            path: None,
            place,
            place: usize::MAX,
            plugin: None,
            println!("{line}");
            project,
            purpose,
            r.bytes,
            r.changed,
            r.elaborated,
            r.file_checks,
            r.items,
            r.modules,
            r.site.file == antt_elab::scope::FileId(0)
            r.tree,
            r.unopened,
            reference,
            rests_on: (
            rests_on: checked.rests_on,
            rests_on: Default::default(),
            rests_on_a_hole: false,
            rests_on_a_hole: rests_on_a_hole(m),
            return format!(
            return Some(edit.clone());
            return Vec::new();
            root.display()
            rows: Vec::new(),
            run_tree(
            run_tree(&LIB, purpose, theirs, n, seed)
            s,
            s,
            s,
            scratch,
            seed,
            self,
            self,
            self.end,
            self.failures.push(format!(
            self.importers.entry(target).or_default().push(importer);
            self.kind.name(),
            self.site,
            self.src[g.start..self.start(a)].trim().is_empty()
            self.start,
            self.text
            self.tree.label, self.seed,
            serial: 0,
            singles
            site = edit.site.clone();
            site,
            site: "-".into(),
            site: format!("bench for {purpose}"),
            snap.insert(key.clone(), snapped).is_none(),
            Some((edit, _)) => format!("ANTT_ORACLE_FILE={} ", self.ws.rel(&edit.file)),
            Some(_) => scratch.join(OUTSIDE).join(tree.root),
            Some(_) => {}
            Some(b) => (b.text != f.text, b.items != f.items),
            Some(m) => format!("{}/{} decls not admitted", m.not_admitted, m.decls),
            Some(m) if m.accepted => format!("all {} decls admitted", m.decls),
            Some(m) if m.stopped => "stopped before its end".to_string(),
            Some(x) if x != v => out.push(format!("{k}: fresh {v} ≠ {other} {x}")),
            src.display()
            src: src.into(),
            stack,
            stands: false,
            stands: matches!(
            std::fs::copy(&src, &dst)
            std::fs::copy(&src, &dst)
            std::thread::spawn(move || {
            std::thread::spawn(move || {
            std::thread::spawn(move || {
            stopped: checked.stopped,
            stopped: false,
            stopped: m.stopped.is_some(),
            struct Bare<'s> {
            tactic_calls: None,
            text: render(m),
            text: String::new(),
            then_drawn: None,
            threads: 2,
            top || !entry.file_type().is_ok_and(|t| t.is_symlink()),
            tree,
            tree,
            tree: self.tree.label,
            type Items = Vec<(TokIx, Option<TokIx>)>;
            unopened = unasked.values().filter(|m| m.unopened).count();
            unopened,
            unopened,
            unopened: 0,
            unopened: false,
            unopened: matches!(&m.checked_file, antt_elab::session::CheckedFile::Held(how) if how.unopened()),
            unused: checked.unused,
            verdict: antt_elab::session::Verdict::Accepted,
            verdict: m.verdict(),
            walked: checked.walked,
            workers.push(run_tree(tree, purpose, share, n, seed));
            write(&edit.file, &new);
            ws,
            ws.resolve_every_file(&cache);
            {
            {
            {
            || body_line)
            || line.starts_with(b"--@ head ")
            || line.starts_with(b"--@ notes ")
            || line.starts_with(b"--@ saw ")
            || line.starts_with(b"--@ seal ")
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            })
            })
            })
            })
            });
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
            };
            };
            };
            };
            };
            };
        !lines.is_empty(),
        !reference
        "  (site: what was edited; edited module, fresh: its verdict in the fresh run; modules: in the directory run; re-elab: modules the warm run elaborated rather than loaded; unopened: modules that the run with session_wanted false left unopened; changed: modules whose fresh report or kernel items differ from before the edit (step figures count); files: single-file checks run; items, bytes: kernel items and artifacts that differed from the fresh run's, in the warm run and in that one together — any is a failure)"
        "--@ antt-checked 14\n--@ import lib.X sha256:e1 sha256:x1\n--@ declarations 2\nBOD"
        "--ignored incremental_oracle_every_edit_under_grind",
        "A check over a cache and a check from nothing disagree after a child module came or went:\n{}",
        "antt-incr-oracle-{label}-{}-{}",
        "ANTT_ORACLE_OUTSIDE must be an absolute path, and is {from}"
        "ANTT_ORACLE_OUTSIDE_ROOT must be relative to ANTT_ORACLE_OUTSIDE, and is {root}"
        "bytes"
        "changed",
        "decl {} kind={} span={}..{} signature={} status={} steps(elab={} kernel={} generated={}) metas(created={} solved={}){}",
        "edited module",
        "edited module, fresh",
        "files",
        "headers equal; the bodies differ ({} vs {} bytes in all)",
        "in leg (vi) no module ever stood as judged after an edit, so it has held nothing that leg (iii) does not"
        "in leg (vi) no module ever stood that waits for a refused declaration, so no edit here has broken a declaration that another module rests on"
        "in leg (vii) no module ever stood that states a hole or rests on one, so it has held nothing of what a line keeps of holes"
        "INCREMENTAL-ORACLE {header}: {} scenario(s) and {} no-edit bench check(s)\n{}",
        "INCREMENTAL-ORACLE: {} failure(s), printed above",
        "incremental_oracle_every_edit_of_the_axioms_fixture",
        "items",
        "kind",
        "leg (v) found every module above every edit, so it has held nothing"
        "module {} library={} accepted={}",
        "modules",
        "no edit scenario ran: ANTT_ORACLE_KINDS / ANTT_ORACLE_TREES / ANTT_ORACLE_FILE selected nothing with a site, or ANTT_ORACLE_N=0"
        "no edit to write: no kind (of those that ANTT_ORACLE_KINDS names, if set) has a site in the tree's libraries"
        "pub mod M\npub mod Other\npub mod Passes\npub mod ByPath\npub mod ByName\npub mod ByRow\n";
        "re-elab",
        "site",
        "tree",
        "unopened",
        "What antt says depends on the order in which modules were loaded. Below, \"fresh\" is the usual order and \"warm\" the other one:\n{}",
        "{:<9} {:<46} {:<40} {:<36} {:<30} {:>7} {:>8} {:>8} {:>7} {:>5} {:>6} {:>6}  verdict",
        "{} declaration(s) with holes, {} goal(s)",
        "{} does not hold today's edits of the fixture ({summary}): the fixture or a kind of edit has changed. Write it anew: ANTT_ORACLE_REWRITE=1 cargo test -p antt --test incremental_oracle the_edits_of_the_fixture_are_written_down",
        && antt_elab::artifact::Header::parse(entry).is_ok_and(|head| head.refused.is_empty())
        && antt_elab::artifact::Header::parse(entry).is_ok_and(|head| {
        &AXIOMS,
        &format!(
        &format!("every edit of {} (seed {seed})", tree.label),
        &format!("over lib/ and the incr fixture (seed {seed}, {n} edit(s) per kind)"),
        &format!("over the features (seed {seed}, {n} edit(s) per kind)"),
        &format!("over {labels} (seed {seed}, {n} edit(s) per kind)"),
        &GRIND,
        &self,
        &self,
        ("incr:incr.NamesPrintedPackage", behind_package),
        ("incr:incr.NamesPrintedWhole", whole),
        (0..self.toks.len()).any(|i| self.toks.text(self.src, TokIx(i as u32)) == name)
        (at, at, "pub ".into())
        (Kind::ALL.into_iter().chain(Kind::OF_MARKS))
        (lines, summary)
        (m.decls.iter()).filter(|d| d.status != Status::Admitted || !d.depends_on_holes.is_empty())
        (self.cst.file.iter())
        (self.next() % n as u64) as usize
        (self.start(a), self.end(b))
        (snap, swapped, pairs)
        )
        )
        )
        ));
        ));
        ),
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
        ..CheckOptions::on(stack)
        .any(|v| std::env::var_os(v).is_some())
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .count();
        .expect("ANTT_ORACLE_PRINT is not set: the file to write");
        .filter(|(_, a, b)| a != b)
        .filter(|k| !k.may_lack_a_site_in_lib())
        .filter(|m| !m.origin.loaded() && m.name != "<prelude>")
        .filter(|r| {
        .filter(|s| !s.is_empty())
        .filter_map(|(key, m)| Some((key, m.place, with.get(key)?.place)))
        .flat_map(|&kind| (0..n).map(move |i| (vec![kind], i)))
        .into_iter()
        .iter()
        .iter()
        .map(|(key, a, b)| {
        .map(|i| {
        .map(|i| {
        .map(|m| m.name.as_str())
        .map(|r| (r.occurrence.start as usize, r.occurrence.end as usize))
        .map(|shard| {
        .map(|shard| {
        .map(|shard| {
        .map(|tree: &'static Tree| {
        .values()
        // ([`ModuleReport::walked`]). Not a module that only declares an item which another passes on: the file rests on
        // (a body that was left in its file is like an item that was)
        // (a plain name, and one that needs an escape)
        // (iv) undone: the text as it stood before the scenario, over the cache that has seen the edits: unasked over a copy of it, then warm
        // (of a module that was left unopened the session is to hold none)
        // (of an admitted declaration of a module that is taken from its file, the notes stand beside the rows)
        // (The unasked run loads a module that it opens BY NEED: of the module's definitions and records the session holds those that were asked for. So one
        // (the warm cache may still hold one from before the edit; it no longer matches the
        // `k1+k2#repetition`
        // a group whose head shares a line with something before it (a block's first item on
        // a single kind re-runs as itself with at least repetition+1 edits per kind; a chain as
        // and what it rests on
        // artifacts, byte for byte (or, `cross_shape`, with the reads section set aside): a
        // dependencies first, as `antt check DIR` takes them
        // disagree, and that is a failure, as below.
        // file after an edit below it, and nothing would say so
        // file: no edge. Where a module was accepted and its record names no module file of the tree, this function and the session
        // FNV-1a over the words, folded with the seed
        // from, as snapshots; both move along a chain
        // hashes included, so that nothing comparing hashes can tell the two apart
        // header's `use` lines name count too, used or not, found as a session finds them, by the project file and the `mod` lines.
        // kernel items: an item LOADED from an artifact must be the item elaboration gives,
        // left unopened
        // lines of the runs without the flag
        // may be the fresh run's alone, with what the table lists under it. All else of the module is to be there, and what is there is to be the fresh run's. That the
        // module the fresh run left no entry for is not compared
        // no edit, and `session_wanted` false: the run leaves every module unopened and agrees
        // no edit, over the record that that run left: the run agrees, and every module of a library that is checked stands, one that states an axiom too, but for
        // no edit, under `--allow-holes`, over the same: the run agrees with the reference run, in which all was admitted, so that the flag bears on nothing; and every such module stands, by the
        // no edit: the warm run loads every module and agrees
        // one that has no checked file
        // reports
        // rest can come in, and is then what a whole load brings, is held by antt-elab's own tests/filled.rs, which can reach the loader.)
        // run with no cache at all
        // session disagree. That is a failure: without the edge the importer would never be checked as a single
        // source and is read by no one — were it read, a report would differ)
        // that one through the module that passes the item on, and is to count as resting on it indirectly. A built-in module is no
        // That record is short for a module that stopped part-way, and empty for one that was never scope-checked. So the modules that the
        // the `where` line) is not a whole-line range: leave it out
        // the file's own report, shaped like a module's (a file check never writes its artifact)
        // the module's verdict, and its part of the run's list of axioms, by name and place: whatever the warm run elaborated, loaded or
        // the reference for "changed" (fresh before the edit) and the cache the warm run starts
        // the scenarios use a run into an EMPTY cache as "fresh": that must be the same as a
        // Where a module was accepted and a line of it names no module file of the tree, this function and the
        // Which module files a file rests on is read off the reference run's own record: the modules that a name of the file led into
        _ => (Kind::ALL.to_vec(), Vec::new()),
        _ => default,
        _ => PORTS.iter().collect(),
        a.len(),
        add_session(
        all.extend(wrong);
        all.is_empty(),
        all.join("\n")
        allow_holes: bool,
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(
        at = *e;
        at.display()
        b
        b.cache_with_record = unasked_cache;
        b.len()
        b.rows.push(Row {
        Box::leak(value.into_boxed_str())
        c.absorb(compare(
        c.absorb(compare("", &b.reference, &warm, false));
        c.absorb(compare(&tag, &b.reference, &again, false));
        c.absorb(compare(UNASKED, &b.reference, &unasked, false));
        c.absorb(compare(UNDONE, &self.reference, &warm, false));
        c.messages
        c.messages.extend(f);
        c.messages.extend(msgs);
        c.messages.extend(same_places(&tag, &unasked, &again));
        cache: cache.map(|dir| antt_elab::session::Cache {
        cache: Option<&Path>,
        cache: Option<&Path>,
        copies: &["lib", "port/collections", "port/seplogic"],
        copies: &["lib", "port/collections"],
        copies: &["lib"],
        copies: &["port/cubical"],
        copies: &[],
        copy_dir(&b.cache0, &unasked_cache);
        copy_dir(&b.cache0, &warm_cache);
        copy_dir(&b.cache_with_record, &again_cache);
        copy_dir(&b.cache_with_record, &flag_cache);
        copy_dir(&self.cache0, &state);
        copy_dir(&state, &unasked_cache);
        counts.declarations, counts.goals
        d
        d.counters.metas_created,
        d.counters.metas_solved,
        d.kind.name(),
        d.name,
        d.signature.name(),
        d.span.end,
        d.span.start,
        d.status.name(),
        d.steps.elaboration,
        d.steps.generated,
        d.steps.kernel,
        dir: cache.to_path_buf(),
        end,
        eprintln!(
        every_kind_has_a_site: false,
        every_kind_has_a_site: false,
        every_kind_has_a_site: false,
        every_kind_has_a_site: false,
        every_kind_has_a_site: false,
        failures.is_empty(),
        failures.len()
        file: file.to_path_buf(),
        find(self, &self.cst.file, d)
        fn find(p: &Parsed<'_>, ids: &[DeclId], d: DeclId) -> Option<Vec<DeclId>> {
        fn walk(p: &Parsed<'_>, ids: &[DeclId], ctx: Ctx, out: &mut Vec<Group>) {
        fn walk(p: &Parsed<'_>, ids: &[DeclId], out: &mut Vec<DeclId>) {
        for &kind in &singles {
        for (file, f) in self.files.iter().filter(|(_, f)| f.own) {
        for (i, &kind) in kinds.iter().enumerate() {
        for (k, childs_file) in [("K", "M/K.antt"), ("k_s", "M/k_s.antt")] {
        for (key, _) in (flagged.iter()).filter(|(_, m)| is_to_stand(m) && !m.stands) {
        for (key, _) in again.iter().filter(|(_, m)| is_to_stand(m) && !m.stands) {
        for (key, m) in &reference {
        for (key, m) in &unasked {
        for (key, m) in &warm {
        for (key, m) in reference {
        for (p, f) in &self.files {
        for (path, f) in &self.files {
        for (path, f) in &self.files {
        for (swapped, line) in said {
        for (target, importer) in edges {
        for c in tree.copies {
        for e in &d.errors {
        for file in files {
        for g in &d.goals {
        for i in (1..files.len()).rev() {
        for i in 0..random_chains {
        for i in 0..threads {
        for k in self
        for k in self
        for k in self
        for line in goal_text(g).lines() {
        for line in obligation_text(o).lines() {
        for note in d.noted.iter().chain(beside.flat_map(|it| &it.noted)) {
        for o in &d.obligations {
        for w in words {
        for_a_report: true,
        format!(
        format!("module {key}'s report does not print `{spelling}`, which the module is there for")
        format!("{head}…")
        format!("{head}…[+{} chars]", s.chars().count() - n)
        format!("{session}:<prelude>"),
        gs.windows(2)
        if !a.contains_key(k) {
        if !diffs.is_empty() {
        if !fresh.contains_key(key) {
        if !ok {
        if !ok {
        if !text_changed && !items_changed {
        if (f.verdict, &f.axioms) != (w.verdict, &w.axioms) {
        if (f.verdict, &f.axioms) != (w.verdict, &w.axioms) {
        if body_line {
        if d.assumed { " assumed" } else { "" }
        if d.body != antt_terms::globals::DefBody::Withheld {
        if f.of_holes != w.of_holes {
        if f.rests_on != w.rests_on {
        if let (Some(a), Some(b)) = (&f.artifact, &w.artifact)
        if let Some((edit, _)) = &self.forced
        if let Some(a) = &m.artifact {
        if let Some(fa) = &f.artifact {
        if let Some(from) = tree.outside {
        if line.starts_with(b"--@ reads ") {
        if own(edited) {
        if path.is_dir() {
        if rests {
        if serves_its_module(fa) && fa == c0 && warm.get(key).is_some_and(|w| !w.origin.loaded()) {
        if singles.iter().any(|kind| kind.asks_for_resolutions()) {
        if src.is_dir() && skip.iter().any(|s| entry.file_name() == s.as_str()) {
        if src.is_dir() {
        if src.is_dir() {
        if tag.contains(UNASKED) && w.origin.loaded() {
        if warm.get(key).is_some_and(|w| w.origin.loaded()) {
        if x != y {
        items
        kept,
        kind,
        Kind::AbbreviationToggled => {
        Kind::AbbreviationToggled,
        Kind::AlphaRenamed | Kind::ImplicitRenamed => {
        Kind::AlphaRenamed,
        Kind::BodiesSwapped => {
        Kind::BodiesSwapped,
        Kind::BodyEta => {
        Kind::BodyEta,
        Kind::BodyHole,
        Kind::BodyParens | Kind::BodyHole | Kind::BodyRetyped => {
        Kind::BodyParens,
        Kind::BodyRetyped,
        Kind::BodyWrapped => {
        Kind::BodyWrapped,
        Kind::BracketsBecomeBraces => {
        Kind::BracketsBecomeBraces,
        Kind::ClausesSwapped => {
        Kind::ClausesSwapped,
        Kind::Comment => {
        Kind::Comment,
        Kind::ComparableDefsReordered,
        Kind::ConstructorAdded | Kind::ConstructorRemoved | Kind::ConstructorsReordered => {
        Kind::ConstructorAdded,
        Kind::ConstructorFieldDoubled
        Kind::ConstructorFieldDoubled,
        Kind::ConstructorFieldsSwapped,
        Kind::ConstructorFieldTypesCrossed => {
        Kind::ConstructorFieldTypesCrossed,
        Kind::ConstructorImplicitMadeExplicit,
        Kind::ConstructorNamesSwapped | Kind::FieldNamesSwapped => {
        Kind::ConstructorNamesSwapped,
        Kind::ConstructorRemoved,
        Kind::ConstructorsReordered,
        Kind::DeclInserted | Kind::ModuleBlockInserted => {
        Kind::DeclInserted,
        Kind::DeclRemoved => {
        Kind::DeclRemoved,
        Kind::DeclsReordered | Kind::ComparableDefsReordered => {
        Kind::DeclsReordered,
        Kind::FieldAdded => {
        Kind::FieldAdded,
        Kind::FieldNamesSwapped,
        Kind::FieldPubToggled => {
        Kind::FieldPubToggled,
        Kind::FieldRemoved => {
        Kind::FieldRemoved,
        Kind::FieldTypesSwapped => {
        Kind::FieldTypesSwapped,
        Kind::FixityChanged => {
        Kind::FixityChanged,
        Kind::HeaderPubToggled => {
        Kind::HeaderPubToggled,
        Kind::HeldTextAdded => {
        Kind::HeldTextAdded,
        Kind::ImplicitMadeExplicit => {
        Kind::ImplicitMadeExplicit,
        Kind::ImplicitRenamed,
        Kind::InstanceToggled | Kind::PatternToggled => {
        Kind::InstanceToggled,
        Kind::ItemsSwapped
        Kind::ItemsSwapped,
        Kind::LamBinderRenamed => {
        Kind::LamBinderRenamed,
        Kind::LevelParamAdded => {
        Kind::LevelParamAdded,
        Kind::ModuleBlockInserted,
        Kind::OpenNamesCrossed,
        Kind::PatternToggled,
        Kind::PubDeclInserted | Kind::PubOperatorInserted => {
        Kind::PubDeclInserted,
        Kind::PubOperatorInserted,
        Kind::PubSameSpelledDataInserted => {
        Kind::PubSameSpelledDataInserted,
        Kind::PubToggled => {
        Kind::PubToggled,
        Kind::SameSpelledDataInserted => {
        Kind::SameSpelledDataInserted,
        Kind::SameSpelledLeavesSwapped,
        Kind::SetMemberDropped | Kind::SetMembersSwapped | Kind::SetMemberTurned => {
        Kind::SetMemberDropped,
        Kind::SetMembersSwapped,
        Kind::SetMemberTurned,
        Kind::TypeChanged => {
        Kind::TypeChanged,
        Kind::UseAliasesSwapped => {
        Kind::UseAliasesSwapped,
        Kind::UseItemDropped => {
        Kind::UseItemDropped,
        Kind::UseLineAdded => {
        Kind::UseLineAdded,
        Kind::UseLinesSwapped => {
        Kind::UseLinesSwapped,
        Kind::UseNamesCrossed,
        Kind::ValueTurned => {
        Kind::ValueTurned,
        kinds.extend(Kind::OF_MARKS);
        label: "collections",
        label: "cubical",
        label: "native",
        label: "seplogic",
        label: OUTSIDE,
        last_resort
        last_resort: false,
        let (a, b) = self.cst.expr_toks(e);
        let (at, kind, words) = (note.at, note.kind.key(), note.words());
        let (files, rejected) = (
        let (mut lines, mut edits, mut kinds) = (String::new(), 0, 0);
        let (mut nchanged, mut elaborated, mut unopened, mut file_checks) = (0, 0, 0, 0);
        let (mut snap, mut swapped, mut pairs) = (RunSnap::new(), 0, 0);
        let (nchanged, elaborated, f) = reuse_check("", &b.reference, &b.reference, &warm, false);
        let (said, wrong) =
        let (Some(fa), Some(c0)) = (&f.artifact, start.get(&f.name)) else {
        let (src, dst) = (entry.path(), to.join(entry.file_name()));
        let (src, dst) = (entry.path(), to.join(entry.file_name()));
        let (text_changed, items_changed) = match before.get(key) {
        let _ = std::fs::remove_dir_all(&again_cache);
        let _ = std::fs::remove_dir_all(&flag_cache);
        let _ = std::fs::remove_dir_all(&flag_cache);
        let _ = std::fs::remove_dir_all(&record_cache);
        let _ = std::fs::remove_dir_all(&state);
        let _ = std::fs::remove_dir_all(&unasked_cache);
        let _ = std::fs::remove_dir_all(&warm_cache);
        let _ = std::fs::remove_dir_all(&ws.scratch);
        let _ = writeln!(
        let _ = writeln!(
        let _ = writeln!(
        let _ = writeln!(s, "  depends on axioms: {}", d.depends_on_axioms.join(", "));
        let _ = writeln!(s, "  depends on holes: {}", d.depends_on_holes.join(", "));
        let _ = writeln!(s, "  depends on holes: {}", d.depends_on_holes.join(", "));
        let _ = writeln!(s, "  error: {}", e.render(&m.src));
        let _ = writeln!(s, "  note at {}..{} ({kind}): {words}", at.start, at.end);
        let _ = writeln!(s, "fresh | {}", ellipsis(l, 400));
        let _ = writeln!(s, "stopped: {}", e.render(&m.src));
        let _ = writeln!(s, "{other}| {}", ellipsis(l, 400));
        let again = b.ws.run_dir_unasked(&again_cache);
        let again_cache = b.dir("record");
        let all = scenarios(tree, &singles, &chains, random, n, seed);
        let at = self.start(self.decl_toks(d).0);
        let beside = kept
        let body_line = line.starts_with(b"--@ body ");
        let cache = ws.scratch.join("cache");
        let cache0 = ws.scratch.join("cache0");
        let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
        let checked = antt_elab::session::check_path(path, &src, self.opts(cache));
        let d = self.ws.scratch.join(format!("{label}-{}", self.serial));
        let direct: Vec<&Path> = (self.importers.get(edited).into_iter().flatten())
        let drawn = scenarios(&LIB, &all, &[], random, 0, seed);
        let end = bytes[pos..]
        let entry = entry.unwrap_or_else(|e| panic!("{}: {e}", from.display()));
        let entry = entry.unwrap_or_else(|e| panic!("{}: {e}", from.display()));
        let extra = if la.len() > lb.len() {
        let file_of: BTreeMap<&str, &PathBuf> = (reference.values())
        let flag_cache = b.dir("flag");
        let flag_cache = self.dir("flag");
        let flagged = b.ws.run_dir_with_holes(&flag_cache, false);
        let fresh = fresh_last.expect("at least one edit");
        let gs = self.groups();
        let hash = g.data_hash(x.id).expect("held");
        let hash = g.record_hash(r.id).expect("held");
        let head: String = s.chars().take(n).collect();
        let head: String = s.chars().take(width - 1).collect();
        let id = g.lookup(&d.name).expect("held");
        let iface = g.iface_hash(id).expect("held");
        let in_the_first_file = |file: &&PathBuf| match (&self.forced, self.then_drawn) {
        let indirect = (self.reach(edited).into_iter())
        let is_to_stand = |m: &ModSnap| m.own && m.accepted;
        let key = format!("{session}:{}", m.name);
        let label = names.join("+");
        let libs: Vec<usize> = (0..project.libraries.len())
        let line = &bytes[pos..end];
        let modules = count_modules(&b.reference);
        let mut b = Bench {
        let mut before = self.reference.clone();
        let mut began_from: BTreeMap<PathBuf, String> = BTreeMap::new();
        let mut c = Cmp::default();
        let mut c = compare(
        let mut cut_short = String::new();
        let mut diffs = item_diffs(if w.unopened { &none } else { &f.items }, &w.items, "warm");
        let mut edges: BTreeSet<(PathBuf, PathBuf)> = BTreeSet::new();
        let mut edits: Vec<String> = Vec::new();
        let mut files: Vec<&PathBuf> = self.ws.files.keys().filter(in_the_first_file).collect();
        let mut fresh_last: Option<RunSnap> = None;
        let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut key = String::new();
        let mut last_resort = None;
        let mut modules = checked.modules;
        let mut msgs = Vec::new();
        let mut n = format!("{base}'");
        let mut out = String::with_capacity(src.len() + self.text.len());
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut pick = |cands: Vec<&Path>| {
        let mut rng = Rng::for_scenario(self.seed, &words);
        let mut s = format!(
        let mut seen = BTreeSet::new();
        let mut site = String::new();
        let mut snap = RunSnap::new();
        let mut snap = RunSnap::new();
        let mut snap = RunSnap::new();
        let mut start = entries_by_name(&self.reference);
        let mut todo = vec![file];
        let mut words = vec![self.tree.label];
        let mut work: Vec<(&UseDecl, &UseTree)> = (self.cst.file.iter().rev())
        let mut wrong = Vec::new();
        let mut ws = Ws::new(tree, stack);
        let mut ws = Ws::new(tree, stack);
        let mut x = self.0;
        let n = match &self.forced {
        let name = key.split_once(' ').map_or(key.as_str(), |(_, n)| n);
        let names: Vec<&str> = kinds.iter().map(|k| k.name()).collect();
        let next = AtomicUsize::new(0);
        let none = BTreeMap::new();
        let of_the_tree: Vec<&Row> = rows
        let off = b.ws.run_dir(None);
        let ok = c.messages.is_empty();
        let ok = c.messages.is_empty();
        let outcome = match fresh.get(&key) {
        let over: BTreeSet<&Path> = (stopped.filter_map(|m| m.path.as_deref()))
        let own = |p: &Path| self.files.get(p).is_some_and(|f| f.own);
        let own: Vec<&ModuleFile> = ws.files.values().filter(|f| f.own).collect();
        let own: Vec<_> = self.files.iter().filter(|(_, f)| f.own).collect();
        let owner = antt_text::show::may_be_its_module(name)
        let path = entry.expect("an entry").path();
        let project =
        let purpose = b.purpose.clone();
        let record_cache = self.dir("record");
        let reference = ws.run_dir(Some(&cache));
        let reference = ws.run_dir(Some(&cache0));
        let rep = repetition.to_string();
        let rerun = format!(
        let root = match tree.outside {
        let s = self.start(t);
        let scratch = scratch(tree.label);
        let snapped = ModSnap {
        let Some(items) = self.block_of(sig) else {
        let Some(w) = warm.get(key) else {
        let Some(w) = with.get(key) else {
        let spec = if kinds.len() > 1 {
        let src = read(path);
        let state = self.dir("state");
        let stopped = run.values().filter(|m| m.stopped);
        let summary = format!(
        let tag = format!("{FLAGGED}{UNASKED}");
        let tag = format!("{RECORD}{UNASKED}");
        let test = if let Some((_, test)) = &self.forced {
        let text = String::from_utf8_lossy(line);
        let threads = per_tree.min(all.len()).max(1);
        let unasked = b.ws.run_dir_unasked(&unasked_cache);
        let unasked = self.ws.run_dir_unasked(&unasked_cache);
        let unasked_cache = b.dir("unasked");
        let unasked_cache = self.dir("undone-unasked");
        let unopened = unasked.values().filter(|m| m.unopened).count();
        let v: Vec<&str> = text.trim_end().split(' ').collect();
        let value = std::env::var(name)
        let warm = b.ws.run_dir(Some(&warm_cache));
        let warm = self.ws.run_dir(Some(&state));
        let warm_cache = b.dir("warm");
        m.accepted()
        m.library.as_deref().unwrap_or("-"),
        m.name,
        match &m.origin {
        match &w.origin {
        match b.get(k) {
        match c {
        match self {
        match self {
        match self.cst.decl(d) {
        match self.cst.decl(d) {
        match self.cst.decl(self.unmarked(d)) {
        match w.join() {
        matches!(
        matches!(
        matches!(self, Origin::Loaded { .. } | Origin::LoadedInPart { .. })
        ModSnap {
        modules.push(ModuleReport {
        move |m| m.path.as_deref().is_some_and(|path| over.contains(path))
        msgs.extend(whole_names_not_printed(tree, &reference));
        n
        n: usize,
        natives: antt_terms::native::NativeSet::none_of(registry),
        nchanged += 1;
        Ok(list) if !list.is_empty() => {
        Ok(list) if !list.is_empty() => {
        Ok(s) if !s.is_empty() => s
        only: None,
        only: None,
        only: None,
        only: None,
        only: None,
        options(cache, self.stack)
        out
        out
        out
        out
        out
        out
        out.entry(owner.to_string())
        out.insert(format!("data {}", x.sorts[0].name), format!("{hash:?}"));
        out.insert(format!("def {}", d.name), format!("{iface:?}"));
        out.insert(format!("record {}", r.name), format!("{hash:?}"));
        out.push(format!(
        out.push_str(&self.text);
        out.push_str(&src[..self.start]);
        out.push_str(&src[self.end..]);
        out.retain(|g| {
        outside: None,
        outside: None,
        outside: None,
        outside: None,
        outside: Some(from),
        OUTSIDE_HELD.load(Ordering::Relaxed) > 0,
        p.strip_prefix(&self.scratch)
        path: &Path,
        Path::new(from).is_absolute(),
        Path::new(root).is_relative(),
        pick(direct.iter().copied().filter(|p| own(p)).collect());
        pick(indirect);
        pos = end;
        println!("INCREMENTAL-ORACLE: wrote {summary}, to {}", at.display());
        purpose: String,
        render_table(&rows)
        return format!(
        return format!(
        return Vec::new();
        return;
        return;
        Rng(h | 1)
        root,
        root: "lib/native",
        root: "port/collections",
        root: "port/cubical",
        root: "port/seplogic",
        Row {
        rows.iter().any(|r| r.kind != "(no edit)" && r.modules > 0),
        rows.iter().filter(|r| r.kind != "(no edit)").count(),
        rows.iter().filter(|r| r.kind == "(no edit)").count(),
        s += &render_decl(m, d);
        s,
        s,
        s,
        s,
        s.to_string()
        s.to_string()
        seed: u64,
        seen
        self.0 = x;
        self.bytes += other.bytes;
        self.items += other.items;
        self.messages.extend(other.messages);
        self.resolutions.get_or_init(|| {
        self.rows.push(Row {
        self.run_dir_for(cache, true)
        self.run_dir_for(Some(cache), false)
        self.run_dir_under(cache, session_wanted, false)
        self.run_dir_under(Some(cache), session_wanted, true)
        self.serial += 1;
        self.src[..at].rfind('\n').map_or(0, |i| i + 1)
        self.src[at..]
        self.src[self.line_start(s)..s]
        self.toks.get(t).line
        self.toks.span(t).end as usize
        self.toks.span(t).start as usize
        self.toks.text(self.src, t)
        self.ws.restore();
        self.ws.restore();
        SERIAL.fetch_add(1, Ordering::Relaxed)
        session_wanted: bool,
        singles.extend(Kind::OF_MARKS);
        site,
        snap
        snap
        snap
        stack: antt_terms::StackBudget,
        stack: antt_terms::StackBudget,
        start,
        std::fs::create_dir_all(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display()));
        std::fs::create_dir_all(file.parent().expect("a folder")).expect("a folder");
        std::fs::write(file, text).unwrap_or_else(|e| panic!("{}: {e}", file.display()))
        std::panic::resume_unwind(p);
        std::process::id(),
        std::thread::scope(|scope| {
        STOOD.load(Ordering::Relaxed) > 0,
        STOOD_IN_PART.load(Ordering::Relaxed) > 0,
        STOOD_OVER_A_HOLE.load(Ordering::Relaxed) > 0,
        t.split(|&c| c == b'\n')
        text,
        text.push_str(&src[at..*s]);
        text.push_str(new);
        threads: 0,
        told.push(s);
        tree: &'static Tree,
        UseTree::Leaf { path, .. } | UseTree::Group { path, .. } => *path,
        walk(self, &self.cst.file, &mut out);
        walk(self, &self.cst.file, Ctx::Top, &mut out);
        while let Decl::Marked { kw, mark, inner } = self.cst.decl(d) {
        while let Some((line, tree)) = work.pop() {
        while let Some(p) = todo.pop() {
        while self.mentions(&n) {
        words.extend(&names);
        words.push(&rep);
        workers,
        workers,
        workers,
        workers,
        workers,
        workers.push(run_tree(&LIB, "chains".into(), chains, n, seed));
        workers.push(run_tree(&LIB, "random chains".into(), drawn, 0, seed));
        write(&at, &lines);
        written == lines,
        wrong
        wrong.is_empty(),
        wrong.join("\n")
        Ws {
        ws.learn_files(&reference);
        ws.learn_files(&reference);
        x ^= x << 25;
        x ^= x >> 12;
        x ^= x >> 27;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
        {
        {
        {
        {
        {
        {
        {
        {
        | Kind::ConstructorFieldsSwapped
        | Kind::ConstructorImplicitMadeExplicit => {
        | Kind::OpenNamesCrossed => {
        | Kind::SameSpelledLeavesSwapped
        | Kind::UseNamesCrossed
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if !(line.starts_with(b"--@ digest ")
        } else if self.tree.label == LIB.label || self.tree.label == INCR.label {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }),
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
    !entry.starts_with(antt_elab::artifact::SOURCE_ONLY_MARK.as_bytes())
    (lo, hi, text)
    (m.decls.iter()).any(|d| d.stands_in_with_holes() || !d.depends_on_holes.is_empty())
    (modules, for_nothing): (&[ModuleReport], &[ModuleReport]),
    (nchanged, elaborated, messages)
    (without.iter())
    )
    ) -> &[Resolution] {
    ) -> Bench {
    ) -> RunSnap {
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
    );
    );
    );
    )];
    .collect()
    .filter(|(key, spelling)| {
    .iter()
    .map(|(key, spelling)| {
    // (a re-run that is narrowed to a kind or two may rightly open everything)
    // (and a note worded as another session words it)
    // (Beside the kernel's items: what the check left in the elaborator's table. A later group asks that table, so every road must leave the same.)
    // (the headers are written by hand: [`write`] would lay the `mod` lines itself)
    // export hash differing: not
    // items "BOD", then a 4-byte reads blob "RRRR" recorded by a session of library `lib`
    // lib/'s chains are of kinds that have a site there: a chain ends at a kind that finds none
    // or `open` line, or the declaration the name belongs to. Most change what the name means.
    // rest (items only)
    // The four below change what a module's TABLE shows to other modules, and nothing that any of them uses.
    // the items differing: not
    // the items, without the reads blob that closes the body region
    // The kinds below leave the text of the declarations that USE a name as it is: they edit a `use`
    // the modules looked at, the blob and its recording session differing: equal sans reads; the
    // the prelude and anything else outside every module: one pseudo-module, compared like the
    // The three below edit a `ruleset`, and leave the text of the declarations that name it as it is.
    /// ([`antt_elab::elab::Table::left_behind`])
    /// (over the directory; the warm run's cache carries over to the next edit), and after the
    /// [`Kind::DeclInserted`] at the top level, and marked `pub`: the module's table gains a row that no text names
    /// [`Kind::SameSpelledDataInserted`] at the top level, the data type marked `pub`, its constructor spelled like a constructor of
    /// [`Ws::run_dir_unasked`], with each library's session asked for those of its own modules alone whose files are among `files`. A library that has none of them
    /// [`Ws::run_dir`] with `session_wanted` false: a file of `cache` that is found valid is left unopened, unless a later module that must ask
    /// [`Ws::run_dir`], or with `session_wanted` false [`Ws::run_dir_unasked`], under `--allow-holes`.
    /// `abbrev` added to a signature that has no mark, or removed from one that has it first (spec §4.14): what
    /// `base'`, with further primes appended while some token of the file spells it.
    /// `cache0` as a run with `session_wanted` false leaves it: with a record of what was judged
    /// `cache` given at that first asking, if any.
    /// `d` has it, and else it comes where it belongs, next to the declaration and under every other mark.
    /// `pub` added to, or removed from, a group's head: other modules can name what it declares, or no longer can
    /// `where` blocks): each non-clause declaration with the `unfolding` line and the clauses that follow
    /// `⦃ ⦄` become `{ }`, on one line or in the whole file: an argument is looked up no longer, or is not found ([`Kind::OF_MARKS`])
    /// a `mod _ (x… : Type 0) where` block holding one definition inserted above a group of
    /// a `pub` data type of the file: for a module that brings the spelling in, or writes it behind a qualifier, the candidate set
    /// a `z` in a body becomes `(s z)`, [`FEATURES`]'s zero its one: what a proof above computes moves, and nothing else ([`Kind::OF_MARKS`])
    /// a change of byte length
    /// a comment line above a group, a trailing comment on one of its lines, or a blank line
    /// a constructor (not the only one) removed from a data type
    /// a constructor added after a data type's first, with that constructor's written type
    /// a constructor's first implicit binder `{x : A}` made explicit `(x : A)`
    /// a constructor's first unnamed field `A →` written twice: the data type is still admitted under the
    /// a data type new to the file, with ONE constructor spelled like a constructor the file
    /// a definition's right-hand side replaced by `Type 0`: a rejection rather than a goal, and
    /// a definition's right-hand side replaced by a hole `?`
    /// a definition's right-hand side wrapped in parentheses (the same term, other bytes)
    /// a field (not the only one) removed from a record. What names it is refused: a declaration, or a `use` line alone, which
    /// a field added at the end of a record, with the first field's written type
    /// a file of a library that the tree checks: single-file checks are run only on these (a
    /// a fixity declaration's level raised by one, or its associativity changed
    /// A kind that asks what a file's names resolve to has the file checked, once for all kinds, its imports from the
    /// a level parameter added to a definition's, data type's or record's head
    /// a line for each panic that the session caught while it elaborated the module
    /// a line held ready behind the mark [`A_LINE_TO_ADD`] loses the mark, so the file imports one more module and uses
    /// a member of a `ruleset` gains the mark `←`, or loses it
    /// a module of the session's own library (not a dependency's)
    /// A path as the repository spells it (relative to the scratch copy's root).
    /// a pattern-free definition `f = e` of function type η-expanded to `f = λ x. (e) x`: a
    /// a right-hand side `e` wrapped as `c (e)`, for a constructor `c : T → T` that the file declares and a
    /// a run of lines, each held ready behind the mark [`TEXT_TO_ADD`], loses the marks. A text says so what no generator can know: a
    /// a signature's first implicit binder `{x : A}` made explicit `(x : A)`
    /// a signature's type replaced by `Type 0`
    /// a site its kind takes only where no file of the tree has one it prefers (`pick_edit`)
    /// A stream of its own for each (seed, words): scenarios seeded this way draw the same edits
    /// a two-line definition with a name new to the file inserted above a group
    /// a whole group (a signature and its clauses, a data type, a record, a block; not a
    /// a λ-bound name in a definition's body renamed likewise (a printing hint in kernel terms)
    /// Adjacent groups of one block, in order (for swapping neighbors).
    /// after each file, so writing all of some sixty files took a good part of a scenario's time.
    /// After the reference run (everything elaborated): learn the module files, and which of them each rests on. A file that the reference run
    /// already declares, inserted above a group: the spelling's candidate set grows, and the
    /// always elaborated; its imports come from `cache` when given and valid,
    /// an EXPLICITLY Π-bound name in a signature renamed to a name new to the file, at its
    /// an IMPLICITLY bound name `{x : A}` of a signature renamed likewise, together with the
    /// an operator with a name new to the file, marked `pub`, with its fixity line, inserted above a group of the top level
    /// and `where` blocks too), its marks taken off.
    /// and agrees, and that one with `session_wanted` false leaves every module UNOPENED and agrees.
    /// and off the head of its file where the run loaded that or left it unopened
    /// and the ones elaborated and admitted in full are written there.
    /// ANTT_ORACLE_SKIP names; `root` is relative to it
    /// before it
    /// binder and at every occurrence the scope checker resolved to it: α-equivalent
    /// both runs would load the first's files, which [`compare`] takes for a fault of its caller's.)
    /// Byte offset just past the line `at` lies on (past its newline, if any).
    /// Byte offset of the start of the line `at` lies on.
    /// cache was in use or the module stopped, else why no artifact could be written
    /// candidates then stand in the other order (the fixture's module Lines is the site). No name
    /// candidates then stand in the other order, and no use means anything else (the fixture's
    /// changes its meaning
    /// changes its meaning, but the order in which a session admits the modules can change
    /// Check every library of the tree, each in one session,
    /// Check one file with its imports (as `antt report FILE` does): the file itself is
    /// Checks each library as [`Ws::run_dir`] does, with its modules named to the session in another order ([`Named`]). The session walks the named modules
    /// clause labels `{x = p}` and puns `{x}` of its group (not `λ {x}` binders in its bodies)
    /// constructors of two data types, or the line is refused. The spelling's
    /// conversion may have to choose between by their order of admission (the fixture's module Order
    /// Copy the tree and run it cold into cache0 (the reference: every module elaborated and
    /// declaration `d`, their marks taken off.
    /// declaration that is not a clause.
    /// declare something: how many changed order, and how many there are. (It is written for trees of one checked library: in a second library's session
    /// declares itself, and a `pub use` line that passes one more name on. StandsUnder is another: a `use` line with a declaration that uses
    /// dependency's file from elsewhere would be checked under its own tree's project file)
    /// depth first, imports before importers, so this is another order that the imports allow. Returns the run, and of the pairs of modules that
    /// differ as text)
    /// different body of the same type, usually still admitted
    /// Each check reserves much address space: under `ulimit -v`, ask for few threads.
    /// elaborated from source: "cached" if its artifact was written, "nothing written" when no
    /// elaborated must parse here too.
    /// Every declaration of the file at any depth (under marks, inside `mod _`, `mutual`
    /// EVERY edit of `kind` that the libraries which the tree checks have a site for, file by file in the order of
    /// Every group `a.b.{…}` of the file's `use` lines, a group inside a group after the one around it: its path as
    /// every kind but those of [`Kind::may_lack_a_site_in_lib`]; a port tree may not)
    /// existing constructor prints qualified wherever a note shows it
    /// fields' written types (two that differ as text): a value `c (λ y. y)` may keep its text at another type
    /// files; then restore the tree.
    /// First and last token of a declaration.
    /// fixity declaration) deleted
    /// for a tree outside this repository: the absolute folder whose contents are copied, less the folders that
    /// grows; one whose report only PRINTS the constructor prints it otherwise (the fixture's module NamesPrinted is the site)
    /// importing it, and one module importing it only indirectly (for a dependency's file, which
    /// imports before importers, and of the modules that are ready the one that stands latest in the usual order. (An order that already has imports first
    /// in reverse alphabetical order
    /// is not checked.
    /// is not itself a target, that makes up to two own modules that reach it).
    /// is such a site, and there the swap changes what a third definition elaborates to)
    /// is taken as it is named. The two orders swap different pairs.)
    /// it did not stop, and each of its declarations is admitted or is an axiom: the modules that get a checked file
    /// it states a hole or rests on one, by its rows
    /// it was not visited: it stands as an earlier run judged it (then it counts as left unopened too)
    /// it, as a byte range over whole lines. The header's lines (`use`, `mod`) and opens are left out.
    /// it, which raises the module in the import graph.)
    /// its artifact written); require that a run with no cache gives the same reports and items,
    /// its artifact's (or source-only marker's) bytes in the cache after the run, if any
    /// its declarations that have notes, with them: as it reported them (a module elaborated this
    /// its kernel items by stable name → kind and hashes; and, under kinds of its own, what the check left in the elaborator's table under the module's names
    /// its key in a directory run's snapshot ("<session>:<module name>"): the session of its own library where the
    /// its name (kernel items carry it as prefix)
    /// its own verdict
    /// its place among the session's reports
    /// its report rendered as text: every field a warm run must reproduce (wall-clock counters
    /// its text as copied, put back after every scenario
    /// kept by the method of the same name
    /// last one also over the edited file and its importers as single
    /// leaned on the definition's body is admitted, or refused again
    /// left out); empty of declarations for a loaded module
    /// libraries depends on another: a bench cannot hold a module that is in two sessions, [`entries_by_name`].)
    /// Loaded from a checked file IN PART, which recorded this many surface declarations as admitted. The module was not admitted whole: what else it declares was
    /// loaded from its artifact, which recorded this many surface declarations
    /// module file → the module files that rest on it directly
    /// module Spelled is the site)
    /// no declaration's reads cover (the fixture's modules HeaderNames, HeaderPasses and HeaderPassedTo read fields of Base's `Point` that
    /// nothing from it. Such a line counts for no module's height, so nothing above the file moves. The text that does
    /// Of a chain whose first edit is forced: the later edits are drawn, as where none is forced. `Some(true)`: in the file of the first edit alone.
    /// of those, the ones of declarations that were admitted: what a checked file in part keeps
    /// one item (a leaf, or a group inside) dropped from a group `from M use …`
    /// one member dropped from a `ruleset`'s list
    /// One scenario: apply `kinds`' edits in turn, checking warm against fresh after each
    /// Pick one edit of `kind` somewhere in the tree (files tried in random order), against
    /// plainly skipped, and the report has a row for each such declaration.
    /// Put every file back as it was copied. Only a file that an edit has changed is written: [`write`] goes through the library's whole folder
    /// raise a module is [`Kind::HeldTextAdded`]'s, in the fixture's module StandsUnder.
    /// reading and writing `cache` when given.
    /// renamed and break
    /// row that means something to ANOTHER module's text. (The fixture's module Names is a site: a name that an importer
    /// run) or as its artifact kept them (a loaded one)
    /// same names, and the constructor takes one argument more
    /// scenario's earlier edits, if any, left it).
    /// signature whose written result type is `T`: usually still admitted, with another value
    /// spelling now means the other item
    /// taken from its file and left unopened: the session holds none of its items
    /// takes an `open` line, a `use` group that brings two items in under one spelling, two `use` lines
    /// that a warm run with no edit LOADS every module
    /// The `use` lines of the file: each as it stands under its marks, and the line.
    /// the axioms that it declares, as the run's list has them ([`antt_elab::session::axioms_of`]): read off its reports where the run elaborated it,
    /// the axioms that it rests on, and those that each of its own axioms rests on
    /// The clauses (`Decl::Def`) that follow signature `sig` in its block, up to the next
    /// The declaration under its marks (`pub` and the like), or itself.
    /// The edit in full, for replaying it by hand (the byte range is against the file as the
    /// the edit that [`Bench::pick_edit`] gives out in place of drawing one, and the test that set it
    /// The edited file's single-file targets, own-library files only: itself, one module
    /// the files' CURRENT text; a last resort only if no file has another. `first`: no edit has been made yet.
    /// The GROUPS of every block of the file (top level, `mod _` and `mutual` bodies,
    /// The items of the block (top level, a `mod _`, `mutual` or `where` block) that holds
    /// The kinds that want a tree with those marks and brackets: the one that [`FEATURES`] holds. ([`Kind::ALL`] has a site for each kind in the `incr` fixture.)
    /// the mark `instance` goes from a signature, or comes on one ([`Kind::OF_MARKS`])
    /// the mark `pattern` goes from an `abbrev`, or comes on one ([`Kind::OF_MARKS`])
    /// The module files that import `file`, transitively.
    /// the modules that a name of its text led into, by their whole names ([`ModuleReport::walked`], [`antt_elab::scope::Led::ByName`])
    /// the NAMES of two constructors of a data type change places, their types stay
    /// the NAMES of two fields of a record change places, their types stay
    /// the one library of the project that is checked, by its name; `None`: each whose sources lie in the tree. (For a project one of whose
    /// the right-hand sides of two clauses of one function swapped (often still admitted)
    /// the right-hand sides of two pattern-free definitions `f = e` of one block, whose written
    /// the rows of its declarations that are neither admitted nor axioms, each rendered as in `text`: a run has these however the module came
    /// the same in an `open r use …` list: each name now projects the other field
    /// the same of a `use` or `mod` line of the header: the name is passed on to other modules, or no longer is
    /// the same of a record's field: outside the record's module it can be projected and given, or no longer can
    /// the same of two definitions of one written type that the text below both names: what
    /// the session reaches it.
    /// the top level or of another such block (the file's later blocks are renumbered by it)
    /// The whitespace before `t` on its line (its indentation when it starts the line).
    /// the written types of a constructor's first two unnamed fields `A → B →` change places (two that
    /// the written TYPES of two fields of a record change places (two that differ as text), their names stay
    /// their paths, against the files as they were copied. Kinds that choose among edits at one site use `rng`.
    /// tree checks that library, else of a library that depends on it
    /// two adjacent `use` lines change places: by preference two that bring in ONE spelling, whose
    /// two adjacent constructors of a data type swapped
    /// two adjacent groups with nothing but blank lines between them swapped
    /// two adjacent members of a `ruleset` change places: the first listed equation that fits is the one applied
    /// two constructors, consecutive among those whose type begins with an unnamed field, exchange those
    /// two leaves of one group `from M use …` exchange the names they bring their items in
    /// two leaves of one group `from M use …` that bring in ONE spelling change places: two
    /// two leaves of one group `from M use …`, or two items of one `open … use …` list, change places: no name
    /// two lines `use M as X` exchange their aliases: `X.n` is now looked for in the other module
    /// types are the same text, change places: both keep name and type, their importers' text stays
    /// under: `x, y` becomes `x as y, y as x`, and `x as p, y as q` becomes `x as q, y as p`. Each
    /// Uniform in 0..n (n > 0).
    /// way; HeaderOps adds a field that is an operator)
    /// what a run under `--allow-holes` tells of its holes ([`told_of_holes`]): such a run has this however the module came
    /// What the names in the text as copied resolve to. The first call checks the file, which lies at `path`, with its imports from `cache`, if any.
    /// what this bench runs, for its baseline row ("kinds a, b" / "chains")
    /// What toggles `pub` on the declaration `d`, as the bytes to replace and the text to put there: the mark goes if
    /// what was edited, for the table ("sym", "data ℤ / negsuc", …)
    /// whatever else runs beside them.
    /// Whether [`candidates`] asks, for this kind, what a file's names resolve to. A kind that asks and is not listed loses only speed.
    /// whether a kind that finds no site anywhere in the tree is a failure (lib/ has a site for
    /// Whether a module reaches one that stopped in `run`. If it has a checked file all the same, since the way leads through a path in a text, it is visited in every run.
    /// Whether lib/ need not have a site for this kind (the `incr` fixture has one for every kind): it
    /// Whether some token of the file spells `name` (a name to insert must not).
    /// with aliases, a `use` line or other text held ready behind a mark, a `ruleset`, or a constructor with an implicit binder.
    /// Work out [`ModuleFile::resolutions`] for each file of the libraries that the tree checks, on ANTT_ORACLE_THREADS threads (default 16).
    /// written and its items.
    /// — the name is part of the definition's interface: callers writing `f {x = e}` are not
    [
    ]
    ];
    ];
    a: &BTreeMap<String, String>,
    AbbreviationToggled,
    accepted: bool,
    all
    all.extend(table.left_behind(globals));
    all.extend_from_slice(chains);
    all: BTreeMap<String, String>,
    AlphaRenamed,
    amiss: Vec<String>,
    antt_terms::with_large_stack(move |stack| {
    artifact: Option<Vec<u8>>,
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert_eq!(
    assert_eq!(artifact_sans_reads(a), artifact_sans_reads(b));
    assert_ne!(artifact_sans_reads(a), artifact_sans_reads(c));
    assert_ne!(artifact_sans_reads(a), artifact_sans_reads(d));
    axioms: Vec<antt_elab::session::ListedAxiom>,
    b: &BTreeMap<String, String>,
    Backward,
    before: &RunSnap,
    BodiesSwapped,
    BodyEta,
    BodyHole,
    BodyParens,
    BodyRetyped,
    BodyWrapped,
    Box::leak(Box::new(Tree {
    BracketsBecomeBraces,
    bytes: usize,
    bytes: usize,
    c
    cache0: PathBuf,
    cache: Option<&Path>,
    cache_with_record: PathBuf,
    caught: Vec<String>,
    chains: &[Scenario],
    changed: usize,
    CheckOptions {
    ClausesSwapped,
    Comment,
    common::write(p, text).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    ComparableDefsReordered,
    cone_grew: bool,
    const ALL: [Kind; 52] = [
    const LIB: &str =
    const OF_MARKS: [Kind; 4] = [
    const PROJECT: &str = r#"{"name":"kids"}"#;
    const TEST: &str = "incremental_oracle_edits_behind_a_broken_proof";
    ConstructorAdded,
    ConstructorFieldDoubled,
    ConstructorFieldsSwapped,
    ConstructorFieldTypesCrossed,
    ConstructorImplicitMadeExplicit,
    ConstructorNamesSwapped,
    ConstructorRemoved,
    ConstructorsReordered,
    copies: &'static [&'static str],
    copies: &["crates/antt/tests/trees/features"],
    copies: &["fixtures/surface/libraries/axioms"],
    copies: &["fixtures/surface/libraries/incr"],
    copies: &["lib", "crates/antt/tests/trees/grind"],
    copies: &["lib"],
    cst: Cst,
    ctx: Ctx,
    DeclInserted,
    DeclRemoved,
    decls: usize,
    DeclsReordered,
    dir
    Elaborated(String),
    elaborated: usize,
    end: usize,
    end: usize,
    eprintln!(
    every_edit_of(
    every_edit_of(
    every_edit_of(&INCR, "incremental_oracle_every_edit_of_the_fixture");
    every_edit_of(&LIB, "--ignored incremental_oracle_every_edit_of_lib");
    every_edit_of_these(&FEATURES, test, kinds);
    every_edit_of_these(tree, test, selected_kinds().0);
    every_kind_has_a_site: bool,
    every_kind_has_a_site: false,
    every_kind_has_a_site: false,
    every_kind_has_a_site: false,
    every_kind_has_a_site: true,
    every_kind_has_a_site: true,
    failures: Vec<String>,
    FieldAdded,
    FieldNamesSwapped,
    FieldPubToggled,
    FieldRemoved,
    FieldTypesSwapped,
    file: &Path,
    file: PathBuf,
    file_checks: usize,
    files: BTreeMap<PathBuf, ModuleFile>,
    FixityChanged,
    fn absorb(&mut self, other: Cmp) {
    fn all_decls(&self) -> Vec<DeclId> {
    fn apply(&self, src: &str) -> String {
    fn asks_for_resolutions(self) -> bool {
    fn below(&mut self, n: usize) -> usize {
    fn block_of(&self, d: DeclId) -> Option<Vec<DeclId>> {
    fn clauses_of(&self, sig: DeclId) -> Vec<DeclId> {
    fn decl_toks(&self, d: DeclId) -> (TokIx, TokIx) {
    fn describe(&self, rel: &str, old_src: &str) -> String {
    fn dir(&mut self, label: &str) -> PathBuf {
    fn empty(tree: &'static str, kind: String, module: String, ok: bool) -> Row {
    fn end(&self, t: TokIx) -> usize {
    fn every_edit(&self, kind: Kind, rng: &mut Rng, cache: Option<&Path>) -> Vec<Edit> {
    fn expr_range(&self, e: antt_elab::cst::ExprId) -> (usize, usize) {
    fn file_targets(&self, edited: &Path, rng: &mut Rng) -> Vec<PathBuf> {
    fn for_scenario(seed: u64, words: &[&str]) -> Rng {
    fn fresh(&self, base: &str) -> String {
    fn group_pairs(&self) -> Vec<(Group, Group)> {
    fn groups(&self) -> Vec<Group> {
    fn head_name(&self, d: DeclId) -> String {
    fn indent_of(&self, t: TokIx) -> String {
    fn learn_files(&mut self, reference: &RunSnap) {
    fn line_end(&self, at: usize) -> usize {
    fn line_of(&self, t: TokIx) -> u32 {
    fn line_start(&self, at: usize) -> usize {
    fn loaded(&self) -> bool {
    fn may_lack_a_site_in_lib(self) -> bool {
    fn mentions(&self, name: &str) -> bool {
    fn name(self) -> &'static str {
    fn new(
    fn new(tree: &Tree, stack: antt_terms::StackBudget) -> Ws {
    fn next(&mut self) -> u64 {
    fn of(m: &ModuleReport) -> Origin {
    fn opts(&self, cache: Option<&Path>) -> CheckOptions {
    fn over_a_stop(&self, run: &RunSnap) -> impl Fn(&ModSnap) -> bool {
    fn pick_edit(&self, kind: Kind, rng: &mut Rng, first: bool) -> Option<Edit> {
    fn pub_toggled(&self, mut d: DeclId) -> (usize, usize, String) {
    fn put(file: &Path, text: &str) {
    fn reach(&self, file: &Path) -> BTreeSet<&Path> {
    fn rel(&self, p: &Path) -> String {
    fn resolutions(
    fn resolve_every_file(&self, cache: &Path) {
    fn restore(&self) {
    fn run_above(&self, cache: &Path, files: &BTreeSet<PathBuf>) -> RunSnap {
    fn run_dir(&self, cache: Option<&Path>) -> RunSnap {
    fn run_dir_for(&self, cache: Option<&Path>, session_wanted: bool) -> RunSnap {
    fn run_dir_named(&self, cache: &Path, how: Named) -> (RunSnap, usize, usize) {
    fn run_dir_unasked(&self, cache: &Path) -> RunSnap {
    fn run_dir_under(
    fn run_dir_with_holes(&self, cache: &Path, session_wanted: bool) -> RunSnap {
    fn run_file(&self, path: &Path, cache: Option<&Path>) -> RunSnap {
    fn scenario(&mut self, kinds: &[Kind], repetition: usize) {
    fn start(&self, t: TokIx) -> usize {
    fn text(&self, t: TokIx) -> &str {
    fn unmarked(&self, d: DeclId) -> DeclId {
    fn use_groups(&self) -> Vec<(TokIx, Vec<&UseTree>)> {
    fn use_lines(&self) -> Vec<(DeclId, &UseDecl)> {
    fn words(&self) -> String {
    for (k, v) in a {
    for (key, f) in fresh {
    for (key, f) in fresh {
    for (key, f) in fresh {
    for (key, f) in fresh {
    for (key, hashes) in all {
    for (place, m) in modules.iter().enumerate() {
    for (s, e, new) in sites {
    for (x, y) in la.iter().zip(&lb) {
    for a in &d.auxiliary {
    for c in s.chars() {
    for d in
    for d in &m.decls {
    for d in g.defs().iter().flatten() {
    for e in &d.errors {
    for entry in std::fs::read_dir(dir).expect("a folder") {
    for entry in std::fs::read_dir(from).unwrap_or_else(|e| panic!("{}: {e}", from.display())) {
    for entry in std::fs::read_dir(from).unwrap_or_else(|e| panic!("{}: {e}", from.display())) {
    for g in &d.goals {
    for k in b.keys() {
    for key in warm.keys() {
    for key in with.keys().filter(|key| !fresh.contains_key(*key)) {
    for l in la.iter().skip(from).take(8) {
    for l in lb.iter().skip(from).take(8) {
    for m in run.values() {
    for note in &d.noted {
    for o in &d.obligations {
    for r in g.records().iter().flatten() {
    for r in rows {
    for tree in trees {
    for tree in trees {
    for w in workers {
    for w in workers {
    for x in g.datas().iter().flatten() {
    forced: Option<(Edit, &'static str)>,
    format!(
    fresh: &RunSnap,
    fresh: &RunSnap,
    globals: &antt_terms::Globals,
    head: DeclId,
    HeaderPubToggled,
    HeldTextAdded,
    if !chains.is_empty() {
    if !d.depends_on_axioms.is_empty() {
    if !d.depends_on_holes.is_empty() {
    if !d.depends_on_unadmitted.is_empty() {
    if !failures.is_empty() {
    if !singles.is_empty() {
    if ["ANTT_ORACLE_KINDS", "ANTT_ORACLE_SEED"]
    if la.is_empty() || lb.is_empty() {
    if la.len() != lb.len() {
    if let Some(e) = &m.stopped {
    if let Some(p) = panics.into_iter().next() {
    if random > 0 {
    if s.chars().count() <= n {
    if s.chars().count() <= width {
    if std::env::var("ANTT_ORACLE_KINDS").is_err() {
    if std::env::var("ANTT_ORACLE_KINDS").is_err() {
    if std::env::var("ANTT_ORACLE_KINDS").is_ok_and(|kinds| !kinds.is_empty()) {
    if std::env::var_os("ANTT_ORACLE_REWRITE").is_some() {
    if tree.label != INCR.label {
    ImplicitMadeExplicit,
    ImplicitRenamed,
    importers: BTreeMap<PathBuf, Vec<PathBuf>>,
    InstanceToggled,
    is_artifact(entry)
    items: BTreeMap<String, String>,
    items: usize,
    items: usize,
    ItemsSwapped,
    key: String,
    kind: Kind,
    kind: Kind,
    kind: String,
    label: "axioms",
    label: "features",
    label: "grind",
    label: "incr",
    label: "lib",
    label: &'static str,
    LamBinderRenamed,
    last_resort: bool,
    LatestFirst,
    led_into: Vec<String>,
    let (from, root) = (var("ANTT_ORACLE_OUTSIDE"), var("ANTT_ORACLE_OUTSIDE_ROOT"));
    let (la, lb) = (lines(a), lines(b));
    let (la, lb): (Vec<&str>, Vec<&str>) = (a.lines().collect(), b.lines().collect());
    let (lines, summary) = every_edit_as_lines(&INCR, "fixtures/surface/libraries/incr/");
    let (lines, summary) = every_edit_as_lines(outside_tree(), "outside/");
    let (lo, hi) = (sites[0].0, sites.last().expect("nonempty").1);
    let (mut kinds, _) = selected_kinds();
    let (mut rows, mut failures, mut panics) = (Vec::new(), Vec::new(), Vec::new());
    let (mut singles, chains) = selected_kinds();
    let (singles, _) = selected_kinds();
    let (singles, chains) = selected_kinds();
    let (singles, chains) = selected_kinds();
    let (whole, behind_package) = ("λ i. incr.Names.tag", "λ i. package.incr.Names.tag");
    let _ = std::fs::remove_dir_all(&dir);
    let _ = writeln!(
    let _ = writeln!(
    let _ = writeln!(
    let _ = writeln!(
    let _ = writeln!(s, "(first {same} line(s) equal)");
    let a = b"--@ antt-checked 14\n--@ import lib.X sha256:e1 sha256:x1\n--@ saw lib.Y sha256:y1\n--@ declarations 2\n--@ notes []\n--@ reads complete 1 4 lib\n--@ digest sha256:d1\n--@ body 7\nBODRRRR";
    let all = scenarios(&FEATURES, &singles, &chains, n * singles.len(), n, seed);
    let all: Vec<Kind> = (singles.iter().copied())
    let at = here().join(INCR.root).join("EDITS.jsonl");
    let b = b"--@ antt-checked 14\n--@ import lib.X sha256:e1 sha256:x1\n--@ saw lib.Z sha256:z1\n--@ declarations 2\n--@ notes [[\"d\",\"data\",[0,1],[[[0,1],\"lib.X.c\"]]]]\n--@ reads complete 2 6 app\n--@ digest sha256:d2\n--@ body 9\nBODSSSSSS";
    let base = option_env!("CARGO_TARGET_TMPDIR").map_or_else(std::env::temp_dir, PathBuf::from);
    let c = b"--@ antt-checked 14\n--@ import lib.X sha256:e1 sha256:x2\n--@ declarations 2\n--@ notes []\n--@ reads complete 1 4 lib\n--@ digest sha256:d1\n--@ body 7\nBODRRRR";
    let counts = m.hole_counts();
    let d = b"--@ antt-checked 14\n--@ import lib.X sha256:e1 sha256:x1\n--@ declarations 2\n--@ notes []\n--@ reads complete 1 4 lib\n--@ digest sha256:d1\n--@ body 7\nBADRRRR";
    let dir = base.join(format!(
    let edited = |r: &&Row| r.kind != "(no edit)" && r.modules > 0;
    let elaborated = warm
    let every = scenarios(&INCR, &singles, &[], 1, n, seed);
    let from = same.saturating_sub(2);
    let kept = m.origin.taken_from_its_file().map_or(&[][..], |it| it.2);
    let kept = String::from_utf8(artifact_sans_reads(a)).unwrap();
    let kind = |w: &str| {
    let known = Kind::ALL.map(Kind::name).join(", ");
    let known = PORTS.iter().map(|t| t.label).collect::<Vec<_>>().join(", ");
    let labels = trees.iter().map(|t| t.label).collect::<Vec<_>>().join(", ");
    let lines = |t: &[u8]| -> Vec<String> {
    let mk = |start: usize, end: usize, text: String, site: String| Edit {
    let mut all = session_items(globals);
    let mut all = Vec::new();
    let mut all: Vec<Scenario> = (singles.iter())
    let mut at = lo;
    let mut blob = 0usize;
    let mut c = Cmp::default();
    let mut items = items_by_module(all, &names);
    let mut messages = Vec::new();
    let mut nchanged = 0;
    let mut out = BTreeMap::new();
    let mut out = BTreeMap::new();
    let mut out = String::from("\"");
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::with_capacity(bytes.len());
    let mut out: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    let mut pos = 0;
    let mut rng = Rng::for_scenario(seed, &[tree.label, "chains"]);
    let mut s = String::new();
    let mut s = String::new();
    let mut s = String::new();
    let mut s = String::new();
    let mut text = String::new();
    let mut told = vec![format!(
    let mut workers = Vec::new();
    let mut workers: Vec<_> = (0..4)
    let n = env_usize("ANTT_ORACLE_N", 1);
    let n = env_usize("ANTT_ORACLE_N", 3);
    let n = env_usize("ANTT_ORACLE_N", 3);
    let names: Vec<&str> = (modules.iter().chain(for_nothing))
    let per_tree = env_usize("ANTT_ORACLE_THREADS", 16) / trees.len().max(1);
    let probe = antt_elab::session::Cache {
    let random = if chains.is_empty() { 2 } else { 0 };
    let random = if chains.is_empty() { n } else { 0 };
    let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
    let rest = items.remove("").unwrap_or_default();
    let rests = rests_on_a_hole(m);
    let same = la.iter().zip(&lb).take_while(|(x, y)| x == y).count();
    let seed = env_usize("ANTT_ORACLE_SEED", 1) as u64;
    let seed = env_usize("ANTT_ORACLE_SEED", 1) as u64;
    let seed = env_usize("ANTT_ORACLE_SEED", 1) as u64;
    let seed = env_usize("ANTT_ORACLE_SEED", 1) as u64;
    let seed = env_usize("ANTT_ORACLE_SEED", 1) as u64;
    let seed = env_usize("ANTT_ORACLE_SEED", 1) as u64;
    let share = |i: usize| all.iter().skip(i).step_by(threads).cloned().collect();
    let test = "--ignored incremental_oracle_every_edit_of_the_features";
    let threads = env_usize("ANTT_ORACLE_THREADS", 16).max(1);
    let threads = env_usize("ANTT_ORACLE_THREADS", 16).max(1);
    let threads = env_usize("ANTT_ORACLE_THREADS", 16).min(all.len()).max(1);
    let to = std::env::var("ANTT_ORACLE_PRINT")
    let to = std::fs::canonicalize(&to).unwrap_or_else(|_| PathBuf::from(&to));
    let trees = selected_ports();
    let trees: BTreeSet<&str> = rows.iter().filter(edited).map(|r| r.tree).collect();
    let var = |name: &str| -> &'static str {
    let workers = (0..threads)
    let workers: Vec<_> = (0..threads)
    let workers: Vec<_> = (0..threads)
    let workers: Vec<_> = [&INCR, &AXIOMS, &LIB]
    let written = std::fs::read_to_string(&at).unwrap_or_default();
    let wrong: Vec<String> = antt_terms::with_large_stack(|stack| {
    LevelParamAdded,
    libs: Vec<usize>,
    Loaded { declarations: usize },
    LoadedInPart { declarations: usize },
    match kind {
    match std::env::var("ANTT_ORACLE_KINDS") {
    match std::env::var("ANTT_ORACLE_TREES") {
    match std::env::var(name) {
    match tree {
    messages: Vec<String>,
    Module,
    module: String,
    ModuleBlockInserted,
    modules: &[&str],
    modules: usize,
    Mutual,
    n: usize,
    n: usize,
    n: usize,
    name: String,
    not_admitted: usize,
    noted: Vec<antt_elab::artifact::NotedDecl>,
    noted_of_the_admitted: Vec<antt_elab::artifact::NotedDecl>,
    of_holes: Vec<String>,
    ok: bool,
    only: None,
    only: None,
    only: None,
    only: Option<&'static str>,
    only: Some("axioms"),
    only: Some("uses"),
    OpenNamesCrossed,
    origin: Origin,
    original: String,
    other: &str,
    out
    out
    out
    out
    out
    out
    out
    out
    out
    out.extend_from_slice(&bytes[pos..bytes.len().saturating_sub(blob).max(pos)]);
    out.push('"');
    outcome: String,
    outside: None,
    outside: None,
    outside: None,
    outside: None,
    outside: None,
    outside: Option<&'static str>,
    own: bool,
    own: bool,
    p: &Parsed<'_>,
    path.rsplit('.').next().unwrap_or(path)
    path: Option<PathBuf>,
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
    PatternToggled,
    place: usize,
    println!("INCREMENTAL-ORACLE: wrote {summary}, to {}", to.display());
    project: antt_elab::project::Project,
    PubDeclInserted,
    PubOperatorInserted,
    PubSameSpelledDataInserted,
    PubToggled,
    purpose: String,
    purpose: String,
    random_chains: usize,
    reference: RunSnap,
    report(
    report(
    report(
    report(
    report(
    resolutions
    resolutions: &dyn Fn() -> &'r [Resolution],
    resolutions: std::sync::OnceLock<Vec<Resolution>>,
    rests_on: (Vec<antt_elab::session::RestedOn>, Vec<Vec<String>>),
    rests_on_a_hole: bool,
    rng: &mut Rng,
    root: "crates/antt/tests/trees/features",
    root: "crates/antt/tests/trees/grind",
    root: "fixtures/surface/libraries/axioms",
    root: "fixtures/surface/libraries/incr",
    root: "lib",
    root: &'static str,
    rows: Vec<Row>,
    run.values().filter(|m| m.name != "<prelude>").count()
    s
    s
    s
    s
    s.lines().map(|l| format!("    {l}\n")).collect()
    SameSpelledDataInserted,
    SameSpelledLeavesSwapped,
    scenarios: Vec<Scenario>,
    scratch: PathBuf,
    seed: u64,
    seed: u64,
    seed: u64,
    serial: usize,
    serves_its_module(entry)
    session: &str,
    SetMemberDropped,
    SetMembersSwapped,
    SetMemberTurned,
    singles: &[Kind],
    site: String,
    site: String,
    snap.insert(
    snap: &mut RunSnap,
    src: &'s str,
    stack: antt_terms::StackBudget,
    stands: bool,
    start: &BTreeMap<String, Vec<u8>>,
    start: usize,
    start: usize,
    static SERIAL: AtomicUsize = AtomicUsize::new(0);
    std::fs::create_dir(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    std::fs::create_dir_all(base).ok();
    std::fs::create_dir_all(to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
    std::fs::create_dir_all(to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
    std::fs::read(probe.path_of(&m.name)).ok()
    std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
    std::thread::spawn(move || {
    stopped: bool,
    table: &antt_elab::elab::Table,
    tag: &str,
    tag: &str,
    text.push_str(&src[at..hi]);
    text: String,
    text: String,
    then_drawn: Option<bool>,
    toks: Tokens,
    told
    Top,
    Tree {
    Tree {
    Tree {
    Tree {
    tree: &'static str,
    tree: &'static Tree,
    tree: &'static Tree,
    tree: &Tree,
    TypeChanged,
    unopened: bool,
    unopened: usize,
    use antt_elab::report::{goal_text, obligation_text};
    use antt_elab::report::{goal_text, obligation_text};
    use antt_elab::session::Status;
    UseAliasesSwapped,
    UseItemDropped,
    UseLineAdded,
    UseLinesSwapped,
    UseNamesCrossed,
    ValueTurned,
    verdict: antt_elab::session::Verdict,
    warm: &RunSnap,
    warm: &RunSnap,
    Where,
    while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
    workers.push(run_tree(&INCR, "every kind".into(), every, n, seed));
    write(Path::new(&to), &lines);
    ws: Ws,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    })
    }))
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Default)]
#[ignore = "hours of CPU: run it on a build box with ANTT_ORACLE_THREADS raised"]
#[ignore = "minutes: each fresh run elaborates lib/native; run after a change to what grind reads of declarations, or to the cache"]
#[ignore = "minutes: run after a change to the look-up of instances, to what a module's table says of a mark, or to the cache"]
#[ignore = "minutes: run after a change to the look-up of instances, to what a module's table says of a mark, or to the cache"]
#[ignore = "minutes: the three port trees and lib/native; run on the build box"]
#[ignore = "needs ANTT_ORACLE_OUTSIDE, ANTT_ORACLE_OUTSIDE_ROOT and ANTT_ORACLE_PRINT (see outside_tree's doc comment)"]
#[path = "../../antt-elab/tests/common/internal.rs"]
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
#[test]
#[test]
#[test]
) -> (usize, usize, Vec<String>) {
) -> BTreeMap<String, BTreeMap<String, String>> {
) -> std::thread::JoinHandle<(Vec<Row>, Vec<String>)> {
) -> Vec<Edit> {
) -> Vec<Scenario> {
) -> Vec<String> {
) -> Vec<String> {
) {
// ------------------------------------------------------------------------- what a run leaves
// --------------------------------------------------------------------------- the workspace
// ------------------------------------------------------------------------------ comparison
// ------------------------------------------------------------------------------ the driver
// ------------------------------------------------------------------------------- plumbing
// -------------------------------------------------------------------------------- the edits
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!        (`a_child_that_comes_beside_another_thing_of_its_spelling_is_seen_over_the_cache` does, over a small tree of its own);
//!        `mod` line of the module or its mark, or leaves a text that does not parse, the modules below it in the tree of modules count as edited too. Of every module that it reports it must
//!        and one importing it indirectly (own-library files only);
//!        as in (ii), over the warm run's cache, which has seen the edits. Both runs must agree with the run from before the edits. So a
//!        edit. So the first of them finds the lines of the runs without the flag, by which it goes too, and from then on the cache has a record of each kind. Each is held to a run under the flag
//!        files with their imports into an empty cache, the edited file, one module importing it
//!        for a module that it stopped, the file from before the edit is still there, and is valid again.);
//!        from nothing (or, where the run of (i) admitted everything, to that run), at the API ([`under_the_flag`]): of each module the verdict, the axioms, the counts of holes, and every row that is not simply admitted or under which a hole stands, with its
//!        goals and what it rests on; and the bytes of its checked file. (`antt report DIR` shows no `depends_on_holes`.) When the edits are undone, one more over the same cache must agree with
//!        judged (`antt_elab`'s `judged`; docs/packaging.md §4.3a, "The record of what was judged"), by which a module that reaches nothing that is other than when it was judged is not
//!        kernel items, and none that has a checked file is made again by the run of (iii). That is what a check rests on that is asked only for what
//!        module must have stood that states a hole or rests on one;
//!        module must stand; in the second of the two runs every module must stand from whose checked file it can be taken, as in (vi); and over all the scenarios of the fixture some
//!        must, and must report the modules in the order of either. When the edits are undone, one more over the same cache must agree with the run from before the edits. And so that
//!        of edits, the directory run's cache has also seen the earlier edits of the chain);
//!        reads' owners' files show, and none of its items is decoded. (This run goes through `check_library`;
//!        reuse is asked for here. A module that the undoing changes may rightly be loaded: where the edited text gave no file to write, as
//!        say what the fresh run over the whole directory says. And OUTSIDE those modules the edit must have moved nothing: no module's fresh report or
//!        scenario's edits are also made in reverse, all at once: a name that an edit introduced, for one, is unused again. (Neither rule on
//!        stand ABOVE it alone: those that reach it through what they import or name by a path, taken over and over ([`Ws::reach`]); where the edit moves a
//!        stands above a change (docs/packaging.md §4.3a, "What stands above a change"). No kind of edit here makes a module come or go
//!        tests/one_session_oracle.rs holds `antt check DIR`'s one session to that.);
//!        that `antt check DIR` sets. A valid file is then left UNOPENED: it is judged by what its
//!        the run from before the edits. [`Kind::BodyHole`] digs a hole in a body, and the undoing fills it again. And so that this leg cannot pass by visiting everything: with no edit every
//!        this leg cannot pass by visiting everything: with no edit every module must stand, and over all the scenarios of the fixture some must; and in the second and third of the
//!        those reach, which is opened for them; and those over a module that stopped;
//!        three, before which nothing was edited, every module must stand from whose checked file it can be taken: all but those with a refusal of their own, or with no file, and what
//!        visited. (The caches of the other legs have no record when a run begins, so there every module is visited.) Each of the three must agree with the fresh run as the run of (iii)
//!   (i)  FRESH: the whole tree into an empty cache (every module elaborated), and, as single
//!   (ii) WARM: the same runs over copies of the cache as it stood before the edit (for a chain
//!   (iii) UNASKED: the directory run once more, over a copy of that cache, with `CheckOptions::session_wanted` false, the flag
//!   (iv) UNDONE: when a scenario's edits have all been made, the text is put back as it was, and the directory is run twice more, as in (iii) and
//!   (v)  ABOVE: after a scenario's first edit, the run of (iii) once more, over a copy of the same cache, asked for the edited module and the modules that
//!   (vi) THE RECORD: after each edit of a scenario, the run of (iii) three times over, over one copy of the cache as a run of that kind left it before the first edit: with its record of what was
//!   (vii) THE RECORD UNDER `--allow-holes`: after each edit of a scenario, a run as in (iii) under the flag, twice over, over one copy of the cache of (vi) as it stood before the first
//! (After an edit that moves the order of two modules or of two declarations nothing is set
//! (In a tree of several libraries a "fresh" run is not wholly this run's kernel's: each
//! 1), the tree, the kind(s) and the repetition, so a scenario re-run alone repeats its edits.
//! `incremental_oracle_edits_behind_a_broken_proof` breaks every definition of the `incr` fixture in turn, and makes a second edit while it is broken.
//! `incremental_oracle_every_edit_of_the_fixture`, makes EVERY edit of every kind in the `incr` fixture, which is
//! `incremental_oracle_every_edit_under_grind` (ignored) in a small library whose proofs call `grind`, and `incremental_oracle_every_edit_of_the_features` (ignored) in a library of what
//! `incremental_oracle_writes_every_edit_of_a_tree` (ignored) makes no edit: it writes those of a tree outside this
//! `the_edits_of_the_fixture_are_written_down` holds the fixture's `EDITS.jsonl` to its edits of today: a test inside antt-elab makes those
//! a module that it looked at changed has its header's lines about other modules rewritten to the current
//! A randomly drawn edit reaches a given read only by chance. So a second test,
//! a run with no cache at all.) Comparing artifacts byte for byte holds
//! And in the single-file legs after a `use-line-added` or a `held-text-added` edit, a module that the file did not reach before the edit is
//! and requires, module by module: the same verdict and the same axioms listed, whatever was loaded or left
//! ANTT_ORACLE_N is the number of edits per kind and of random chains per tree (default 1 over
//! artifact bytes. A module the warm run
//! aside that is not set aside after every edit.)
//! cache after an EDIT — today a whole module's checked artifact (docs/packaging.md §4.3a), later
//! cached one). A module that the unasked run left unopened has no items in the session, so of it the items alone are not
//! checking everything from source gives. The test copies a library tree (antt's own lib/ and
//! collections, seplogic, native); ANTT_ORACLE_KINDS picks kinds by the names the table prints, a chain of
//! compared (and of one that it opened the session holds the definitions that were asked for: those are compared); the report, the notes and the file's bytes are held as a loaded one's, and so are both rules on reuse: a changed module is not
//! declarations admitted, and of every other declaration the very row that the warm run has from the file.) Every module the
//! Deterministic: each scenario draws from its own stream seeded by ANTT_ORACLE_SEED (default
//! digest, the body line that counts it, and the `saw` lines, which go by the reads)
//! DIRECTORY session wrote, an artifact's reads section (with the
//! edit CHANGED (its fresh report or kernel items differ from before the edit) must be one the
//! failure prints the environment line that re-runs its scenario and every edit of it — kind,
//! file, byte range, old and new text, in the order applied — so
//! finer-grained records (docs/parallelism.md, "Incrementality") — must give exactly what
//! fixture. (No kind of edit turns a definition into an axiom or back: `cli_axioms.rs` has that.) `incremental_oracle_every_edit_of_lib` (ignored) does so in lib/,
//! for. And so that the test cannot pass by reusing nothing: the warm runs must load every
//! hashes, and one that looked at nothing that changed has the lines that a fresh run writes, or this test fails.
//! is set aside (`artifact_sans_reads` says why), and with it the notes line, whose text a session
//! it once into a private cache, then, for N random edits of each classified
//! it only with `-- --nocapture` or on failure.
//! It prints a table, one row per scenario (an edit, or a chain of two): the edited module and site, its fresh outcome, how many
//! its artifact claims — admitted in full, that many declarations. (Or, of a module that was taken from a checked file IN PART: not admitted in full, that many
//! kind (the `Kind` enum says what each does), each to one file, runs
//! leave every module unopened, over all the scenarios of a tree it must leave some, and it must never start over, which would open all.
//! lib/, 3 in the ignored test over the ports); ANTT_ORACLE_TREES picks that test's trees (cubical,
//! library has a session of its own, and a later one loads the earlier ones' modules, on trust, from
//! LOADED instead of elaborating has no declaration reports; of it the fresh run must say what
//! module today's rule says is valid (no edit: all of them; after an edit, in the directory
//! modules the warm run re-elaborated and how many the edit changed (the gap between the two is
//! not counted as changed (`reuse_check`'s `cone_grew` says why).
//! notes are compared with the fresh run's in every leg by themselves (`compare`).
//! of another shape can word differently; body, interface, export-set hashes and every
//! other line are still compared, and items and reports exactly as always. A loaded module's
//! repository to a file, for a program that makes them itself and runs `antt check` with and without the cache.
//! run and the single-file runs alike: every module whose fresh artifact is byte for byte the
//! same kernel items with the same hashes, the same entries left in the elaborator's table (`Table::left_behind`, which go with the items below), and the same
//! small enough for that, each as a scenario of its own. `incremental_oracle_every_edit_of_the_axioms_fixture` does so in the `axioms`
//! Some comparisons are deliberately loosened. In the single-file legs, whose warm cache a
//! status, errors word for word, goals, obligations, notes, elaboration and kernel steps), the
//! taken, and a file that a fresh run would write unchanged is. And so that this leg cannot pass by opening everything: with no edit it must
//! the `incr` library fixture, always; the three ports and lib/native on demand) to a scratch directory, checks
//! the edit can also be made by hand in the repository's copy of the file.
//! the files that the run has just written into its empty cache. [`Bench::new`] holds one such run to
//! the finer validity rule to its promise: a module kept valid by its reads although
//! The incremental-checking oracle (cached versus fresh): whatever `antt check` reuses from its
//! the language gained later, with [`Kind::OF_MARKS`] beside the other kinds; `incremental_oracle_chains_of_the_features` (ignored) draws chains of two there.
//! two as `k1+k2#repetition`; ANTT_ORACLE_FILE keeps a test of every edit to the file whose path ends so. A
//! under a host, which builds the fixture's modules through the surface builder (`antt-elab/src/tests/edits.rs`).
//! unopened; the same report (per declaration its kind, span,
//! warm run re-elaborated: a changed module loaded unchanged is the failure this test exists
//! what a finer-grained reuse can win), and the counts behind any failure. `cargo test` shows
/// ([`antt_elab::session::DeclReport::depends_on_axioms`]). No step figure: a row of an admitted declaration of a module that is taken from its file has none.
/// (`antt-elab/src/tests/edits.rs`): what turns a text into calls of the builder is private to that crate, so the edits go to it as data.
/// (default 16) equally, at least one each; each thread has its own copy of its tree. The number of threads does
/// (lib/'s spread over four threads, two chains on a fifth, the fixture's with one chain on a
/// 16), each with its own copy of the tree. `test`: how a re-run line names the calling test.
/// [`artifact_sans_reads`] keeps the import lines and the items, and drops
/// [`copy_dir`] but for the folders named in `skip`, at any depth. A symbolic link is followed where it stands
/// [`every_edit_of`], by the kinds `singles`.
/// `--@ digest` and `--@ head` lines that cover them, the `--@ body` line that counts them, the `--@ saw` lines (the
/// `compare` holds a loaded module's notes to the fresh run's by themselves in every leg. In
/// `cone_grew`: the runs check one FILE and the last edit added a `use` line, so the file may reach modules that it did
/// `cross_shape`: the warm run's cache was written by a session of another SHAPE than the fresh
/// `mutual` or `where` block — or to the space around one. What a kind "should" mean for
/// `n` is the ANTT_ORACLE_N that the failures' re-run lines name.
/// `random_chains` random pairs of `singles`.
/// `resolutions` is the file's resolution table, computed on first call (the renaming kinds
/// `s` as a JSON string.
/// `start..end` is a byte range of the unedited file; `text` replaces it. The edits are those of the libraries whose
/// A file that writes an item as out of reach is looked at in every run, since any module may come to pass the item on.
/// A group of a block: its head declaration with the clauses after it, as whole lines.
/// A library of later features: instances and the brackets `⦃ ⦄`, by a `use` line, a re-export and a glob; `pattern abbrev`; an `open` line, `as` on a label, numbered
/// A library tree the oracle runs over: the repo-relative directories to copy (a dependency
/// A library whose proofs are calls of `grind`, and whose data types, records, definitions and lemmas stand in other modules than the calls.
/// A message for each module that stands at another place among the reports of `with`, a run over a record, than among those of `without`, the same run over none.
/// A module file of the tree.
/// A module's report as text: every field a warm run must reproduce (wall-clock counters left out; a loaded module has
/// A new scratch directory of this test's own (the caller removes it).
/// A note's text is PRINTED text, and the printer asks the whole session questions (is there a
/// A parsed file, for finding edit sites. Sites not in the formatter's layout — a constructor
/// A run's cache entries by module name (what [`load_floor`] compares against).
/// A tree copied to scratch: the project to check, the libraries of it whose sources lie in
/// Add one session's modules to `snap` under `session`. `for_nothing`: the modules that it opened and did not need; their items are left out.
/// admitted, or under which a hole stands. Of such a row: what it is and where, how far it got, its goals and obligations whole, its notes, and the holes beneath it. And the axioms beneath it, if the
/// again.
/// Always on, over antt's own library and the `incr` library fixture: one edit of every kind
/// among [`incremental_oracle_every_edit_of_the_fixture`]'s.)
/// An artifact's bytes with what is set aside where the warm cache was written by a session of another SHAPE than the
/// an empty cache in its usual order and in two others, and the reports, kernel items, table entries and every file of the cache must match. None of
/// and are always compared.
/// and the copy would hold a real folder in its place.
/// ANTT_ORACLE_KINDS or ANTT_ORACLE_SEED is set, other edits are drawn, and it holds nothing.)
/// ANTT_ORACLE_KINDS: single kinds by name, chains as `k1+k2` or `k1+k2#repetition`; unset:
/// ANTT_ORACLE_N random edits of every kind over [`FEATURES`], and as many random chains of two. Each thread has its own copy of the tree.
/// any finer one. (But for a file that serves its module's readers alone: [`serves_its_module`].)
/// Applies no edit. Writes each edit of each kind (only those that ANTT_ORACLE_KINDS names, if set) in [`outside_tree`]
/// as a single replacement from the first site to the last.
/// byte for byte, which also holds the file of a module that was kept on its reads to the fresh one.
/// bytes `bs..be` of the file.
/// checking is not asserted; only that warm and fresh agree about it.
/// declarations count and the ITEMS stay in the comparison. Items and reports are compared
/// denotes another module, and beside a row that a glob brings. Until then a reader's `kids.M.K.x` goes by that other thing. From then on the step is the child's, and what made the other thing is
/// directly in the outermost folder (`top`) and refused below: a session refuses a source folder that holds one,
/// Each edit of each kind (only those that ANTT_ORACLE_KINDS names, if set) in `tree`, one JSON object per line, and a line that sums them up. A
/// environment line that re-runs its scenario and holds each edit of it in full.
/// EVERY edit of every kind in `tree`, not one drawn of each, spread over ANTT_ORACLE_THREADS threads (default
/// Every edit of every kind, and of the kinds of marks, over [`FEATURES`]. (`ANTT_ORACLE_KINDS` picks kinds here too.)
/// Every edit of the `incr` fixture is written down, in the fixture's `EDITS.jsonl`, as [`incremental_oracle_writes_every_edit_of_a_tree`] writes a tree's. A
/// Every file under `dir`, by its path from there.
/// Every kernel item of a session — "def"/"data"/"record" and stable name — with the kernel's
/// every kind per tree and N random chains (or the chains named). The trees share ANTT_ORACLE_THREADS threads
/// every kind, and random chains.
/// Every way `kind` can be applied to the parsed file: candidate edits (the caller picks one).
/// everything else byte for byte.
/// Everything one tree's scenarios share: the workspace, the pre-edit cache and the reference
/// fields, byte literals; `hlevel` and `simp` over a set and over a lemma with an instance argument; `unfold … in` in a `mutual` block, over a definition; a private child that only a path names; one name for a module and a record. Each stands in another module than what reads it. No other tree here holds one.
/// file met in two sessions is two modules (two names, two kernel prefixes; one artifact, since
/// finding every module above.
/// Fit `s` in a table cell of `width`: cut with a single "…".
/// format 13).
/// Fresh against warm (`tag` names the warm run when there are two): every way they disagree.
/// fresh artifact is byte for byte the one in the cache the warm run started from (`start`,
/// fresh run's (the single-file legs): the reads blob at the end of the body and its `--@ reads` line, the
/// from before the edit, or it is new) that the warm run nevertheless LOADED from the cache.
/// hashes of it (a definition's interface and body hash, a declaration's hash). The kernel keeps
/// helper of a definition N of M, "M.N.@where.y" or "M.N.@1", to M). Items of no module (the
/// here; `compare` and `load_floor` still hold them.
/// hold a cached check against a fresh one by a command line of its own. `file` is relative to ANTT_ORACLE_OUTSIDE;
/// holds a file's import cone can word a note differently; the answers to such questions are recorded reads too.
/// holes ([`told_of_holes`]), and the bytes of its checked file, where both runs have one from which the module can be taken. (What the run under the flag cannot file, it leaves alone: there a file
/// How a module entered a session, as far as the oracle cares.
/// how many kernel items (and entries of the elaborator's table) and artifacts differed, for the table.
/// How many of those stood though they were not admitted whole: taken from a checked file in part, with a row for each declaration that was skipped. So that the
/// How many times a module of the `incr` fixture's own library has stood as judged after an edit, in leg (vi): so that the leg cannot pass by visiting every module.
/// How many times a module of the `incr` fixture's own library that states a hole or rests on one has stood as judged, in leg (vii): so that the leg cannot pass without ever meeting such a module.
/// How many times leg (v) has held a module of the `incr` fixture's own library that does not stand above an edit to what it was before the edit: so that the leg cannot pass by
/// in one stated way, and every kind of edit has a site in it (its README tabulates the expected
/// in part of a run without the flag may lie where the run from nothing puts a mark.)
/// in the line that the test prints last.
/// In which order [`Ws::run_dir_named`] names a library's modules.
/// inside those sessions), every module file those sessions read, and which of them rests on which.
/// is set aside ([`artifact_sans_reads`] says what and why); otherwise artifacts are compared
/// Join the workers, print the table, fail with every failure. A failure's text starts with the
/// keyed by module name so that the directory run's snapshot matches a single-file run's
/// Leg (vii): a message for each thing that `with`, a run under `--allow-holes` over a cache, says otherwise than `fresh`, such a run from nothing. Of each module: its verdict, its axioms, what is told of its
/// line's `file` is the file's path in the copy of the tree, less `above`.
/// list of its module files; a module that is not accepted has its edits written like any other, and is counted
/// longer printed it, every comparison would still agree, and the modules would test nothing: so the spellings are held here. A message for each
/// Module `m`'s cache entry (artifact or source-only marker) as the run left it, if any.
/// module of this name; is a name taken), so a session that holds the whole library and one that
/// module states a hole or rests on one: of any other module those are settled only where the run elaborates it or loads it at its turn
/// modules that the reads are of), and the `--@ notes` line.
/// modules) must have been LOADED by the warm run — today's validity rule, as a lower bound on
/// name that prefixes its own ("M.x" to M; "M.N.y" to M.N if that is a module, else to M; but a
/// native extensions enabled are those that the project file names.
/// need it).
/// no declarations).
/// No kind of edit above makes a module come: each is an edit to one file, and the fixture's are replayed under a host. So this test has a small tree of its own, and goes through the oracle's
/// No other tree here holds an axiom. (The fixture's second library, which depends on this one, is left out.)
/// not change which edits are drawn.
/// not reach before. Those modules are beneath the edited file, so the edit cannot have changed them. They are skipped
/// Occurrences (other than the binder itself) that the scope checker resolved to the binder at
/// One concrete edit: replace bytes `start..end` of `file` by `text`.
/// One declaration's part of [`render`].
/// One edit making every replacement in `sites` ((start, end, new text); sorted, disjoint)
/// One module after one run.
/// One row of the table.
/// One run of a project directory (each library of it whose sources lie in the tree, in its own
/// or field that does not start its own line, a group that does not start its line — are
/// oracle cannot pass without ever meeting such a module.
/// Over axioms: after every edit of every kind, each module's verdict and its part of the list of axioms are the fresh run's, whatever the warm
/// prelude's) go under "".
/// re-elaboration per edit).
/// read of the table of `kids.M`. The readers name `kids.M` by its own path, behind a qualifier, and through a row of another module. Then the child goes again.
/// refused, or yields. No path of a reader is listed for the step: the reader is held to what it
/// rejection) is made, each as the first edit of three chains. The second edit of a chain is drawn: a comment in the FAILING module itself; a comment anywhere; another definition broken, anywhere.
/// Returns (modules changed, modules the warm run elaborated, messages).
/// run that wrote it.
/// run took from the cache ([`compare`]), beside all that is held of any tree.
/// run's (a directory session's cache under a single-file check): a note's words can then differ, and part of an artifact
/// runs and its comparison. A child comes to a module beside something else of its spelling, under readers that are kept: beside an item, beside a row that
/// runs three times, so that twice nothing has been edited since; and when a chain is undone, BOTH PROOFS ARE MENDED AT ONCE over those caches. (A single edit of that kind, broken and mended, is
/// separately above, exactly.
/// session) or of one file: module key → module. The key is "<session>:<module name>" — one
/// sixth; each with its own copy of its tree) — half a minute to a minute in all.
/// skipped; every committed library file is in that layout.
/// So each leg runs over caches that hold checked files in part: of the failing module, which every run makes again, and of what waits for it, which is kept. After each edit the record's leg
/// sources lie under the project's folder, not of a dependency from elsewhere. The tree is checked once, for the
/// Split a session's items among its modules: an item belongs to the module with the longest
/// Start a thread that runs `scenarios` over a copy of `tree` of its own. It returns the table rows and every failure.
/// Step figures do not go by the shape, nor by what the cache held before two declarations changed places,
/// test inside antt-elab makes those edits under a HOST, which builds the fixture's modules through the surface builder
/// that ANTT_ORACLE_SKIP lists by name, with commas), and ANTT_ORACLE_OUTSIDE_ROOT, the project's folder under it.
/// that is not as the module's own comment says.
/// the `saw` lines, the notes line, the reads line and blob, the digest and the body line;
/// THE AUTHOR'S LOOP: a proof fails, and the author goes on editing. Every edit of the fixture that BREAKS a definition (its right-hand side becomes `Type 0`, which is a
/// The cache knows what a call of `grind` looked at: after every edit of every kind, a warm run says of each proof what a fresh one says.
/// the copy (each checked in its own session; a dependency listed from elsewhere is elaborated
/// The first header line (a `--@ ` line) where two artifacts differ, or a word about the body.
/// The first lines where two texts part, with a little context (`other`: six letters naming
/// The floor under reuse, so that the oracle cannot pass by reusing nothing: every module whose
/// The folder of the scratch directory that an outside tree is copied into.
/// The import lines whole, the content hash, the source hash, the interface line, the
/// The items of `a` and `b` that differ, in words (`other` names b's side; a is "fresh").
/// The kinds of edit, each applied to ONE declaration — at top level or inside a `mod _`,
/// the legs that compare the WHOLE artifact the reads and the notes line are in that comparison too.
/// The library fixture whose modules declare axioms and rest on them, by a `use` line, by a whole path alone and through another module.
/// The library fixture whose modules exist for incremental checking: each depends on the others
/// The name that a path ends with.
/// The options of a check: `cache` the artifact directory if any. As in `antt check` with no flag, the only
/// The outcome of comparing a fresh run with a warm one: messages (one per disagreement) and
/// The path that a `use` line begins with.
/// The ports and lib/native (`cargo test --test incremental_oracle -- --ignored --nocapture`): N edits of
/// the project lists by relative path must come along) and the one holding the project file.
/// The same over antt's own library, for a nightly run: thousands of edits, hours of CPU.
/// The scenarios over one tree: `n` edits of each of `singles`, then the `chains` given, then
/// the second text's side).
/// the three name spaces disjoint; the kind is in the key regardless.
/// The tree that the environment names: ANTT_ORACLE_OUTSIDE, an absolute folder to copy whole (but for the folders
/// The trees of the ignored test: the three ports, and lib/native, whose project file enables a native extension.
/// these holds a number of the run, so a difference means that something depended on loading order.
/// This test holds the file to what would be written today. To write it anew, run this test with ANTT_ORACLE_REWRITE=1. (Where
/// to the file ANTT_ORACLE_PRINT, one JSON object per line, so that another program can make the same edits and
/// Two modules of the `incr` fixture are there for a whole name that their reports print, in a spelling that an edit changes. If a report no
/// were undone.
/// What [`Bench::scenario`] takes: the kinds of edit, and the repetition.
/// What a message on a run of leg (iv) begins with. There "fresh" is the reference run of [`Bench::new`], and "warm" is the run after the edits
/// What a message on leg (v) begins with, before [`UNASKED`]: its run is of that kind too.
/// What a message on leg (vi) begins with, before [`UNASKED`]: its runs are of that kind too.
/// What a message on leg (vii) begins with, before [`UNASKED`]: its runs are of that kind too.
/// What a message on the run of leg (iii) begins with. There "warm" is that run, and "LOADED" is said also of a module that it left unopened.
/// What a run under `--allow-holes` tells of a module's holes, whether it elaborated the module, loaded it, or let it stand as judged: the counts; and a text for each row that is not simply
/// What antt reports must not depend on the order in which modules are loaded, where their imports allow several. Each tree is checked from
/// What reuse must never do: a module the edit CHANGED (its fresh report or kernel items differ
/// What stands before a `use` line that a text holds ready for [`Kind::UseLineAdded`], at the start of a line.
/// What stands before each line of a text that is held ready for [`Kind::HeldTextAdded`], at the start of the line.
/// Whether a cache entry is an artifact from which its own module can be taken. One that states a declaration which was refused serves the module's readers alone, and every run makes the module
/// Whether a cache entry is an artifact rather than a source-only marker.
/// Whether a module states a hole or rests on one, by its report: a row of it stands in with holes, or has a hole under it.
/// Which kind of block a group stands in.
/// xorshift64*: small, seedable, dependency-free.
];
const A_LINE_TO_ADD: &str = "-- (a line to add) ";
const ABOVE: &str = "(asked only for what stands above the edit) ";
const FLAGGED: &str = "(under --allow-holes, over the records of what was judged) ";
const OUTSIDE: &str = "outside";
const RECORD: &str = "(over the record of what was judged) ";
const TEXT_TO_ADD: &str = "-- (text to add) ";
const UNASKED: &str = "(session_wanted false) ";
const UNDONE: &str = "(the edits undone) ";
enum Ctx {
enum Kind {
enum Named {
enum Origin {
fn a_child_that_comes_beside_another_thing_of_its_spelling_is_seen_over_the_cache() {
fn add_session(
fn artifact_diff(a: &[u8], b: &[u8]) -> String {
fn artifact_of(cache: &Path, m: &ModuleReport) -> Option<Vec<u8>> {
fn artifact_sans_reads(bytes: &[u8]) -> Vec<u8> {
fn artifact_sans_reads_keeps_and_drops_the_right_fields() {
fn bound_by(resolutions: &[Resolution], bs: usize, be: usize) -> Vec<(usize, usize)> {
fn candidates<'r>(
fn cell(s: &str, width: usize) -> String {
fn compare(tag: &str, fresh: &RunSnap, warm: &RunSnap, cross_shape: bool) -> Cmp {
fn copy_dir(from: &Path, to: &Path) {
fn copy_dir_without(from: &Path, to: &Path, skip: &[String], top: bool) {
fn count_modules(run: &RunSnap) -> usize {
fn ellipsis(s: &str, n: usize) -> String {
fn entries_by_name(run: &RunSnap) -> BTreeMap<String, Vec<u8>> {
fn env_usize(name: &str, default: usize) -> usize {
fn every_edit_as_lines(tree: &'static Tree, above: &'static str) -> (String, String) {
fn every_edit_of(tree: &'static Tree, test: &'static str) {
fn every_edit_of_these(tree: &'static Tree, test: &'static str, singles: Vec<Kind>) {
fn files_under(dir: &Path, from: &Path, found: &mut BTreeMap<String, Vec<u8>>) {
fn first_path(tree: &UseTree) -> TokIx {
fn here() -> PathBuf {
fn incremental_oracle_chains_of_the_features() {
fn incremental_oracle_edits_behind_a_broken_proof() {
fn incremental_oracle_every_edit_of_lib() {
fn incremental_oracle_every_edit_of_the_axioms_fixture() {
fn incremental_oracle_every_edit_of_the_features() {
fn incremental_oracle_every_edit_of_the_fixture() {
fn incremental_oracle_every_edit_under_grind() {
fn incremental_oracle_lib() {
fn incremental_oracle_ports() {
fn incremental_oracle_writes_every_edit_of_a_tree() {
fn indent(s: &str) -> String {
fn is_artifact(entry: &[u8]) -> bool {
fn item_diffs(
fn items_by_module(
fn json(s: &str) -> String {
fn last_segment(path: &str) -> &str {
fn lets_its_module_stand(entry: &[u8]) -> bool {
fn load_floor(
fn options(cache: Option<&Path>, stack: antt_terms::StackBudget) -> CheckOptions {
fn outside_tree() -> &'static Tree {
fn read(p: &Path) -> String {
fn rename_edit(src: &str, sites: &[(usize, usize, String)]) -> (usize, usize, String) {
fn render(m: &ModuleReport) -> String {
fn render_decl(m: &ModuleReport, d: &antt_elab::session::DeclReport) -> String {
fn render_table(rows: &[Row]) -> String {
fn report(header: &str, workers: Vec<std::thread::JoinHandle<(Vec<Row>, Vec<String>)>>) {
fn rests_on_a_hole(m: &ModuleReport) -> bool {
fn reuse_check(
fn run_tree(
fn same_places(tag: &str, without: &RunSnap, with: &RunSnap) -> Vec<String> {
fn scenarios(
fn scratch(label: &str) -> PathBuf {
fn selected_kinds() -> (Vec<Kind>, Vec<Scenario>) {
fn selected_ports() -> Vec<&'static Tree> {
fn serves_its_module(entry: &[u8]) -> bool {
fn session_items(g: &antt_terms::Globals) -> BTreeMap<String, String> {
fn text_diff(a: &str, b: &str, other: &str) -> String {
fn the_edits_of_the_fixture_are_written_down() {
fn the_order_in_which_modules_are_loaded_moves_nothing() {
fn told_of_holes(m: &ModuleReport) -> Vec<String> {
fn under_the_flag(tag: &str, fresh: &RunSnap, with: &RunSnap) -> Vec<String> {
fn whole_names_not_printed(tree: &Tree, reference: &RunSnap) -> Vec<String> {
fn write(p: &Path, text: &str) {
impl Bench {
impl Cmp {
impl Edit {
impl Kind {
impl ModuleFile {
impl Origin {
impl Parsed<'_> {
impl Rng {
impl Row {
impl Ws {
mod common;
mod internal;
static AXIOMS: Tree = Tree {
static FEATURES: Tree = Tree {
static GRIND: Tree = Tree {
static INCR: Tree = Tree {
static LIB: Tree = Tree {
static OUTSIDE_HELD: AtomicUsize = AtomicUsize::new(0);
static PORTS: [Tree; 4] = [
static STOOD: AtomicUsize = AtomicUsize::new(0);
static STOOD_IN_PART: AtomicUsize = AtomicUsize::new(0);
static STOOD_OVER_A_HOLE: AtomicUsize = AtomicUsize::new(0);
struct Bench {
struct Cmp {
struct Edit {
struct Group {
struct ModSnap {
struct ModuleFile {
struct Parsed<'s> {
struct Rng(u64);
struct Row {
struct Tree {
struct Ws {
type RunSnap = BTreeMap<String, ModSnap>;
type Scenario = (Vec<Kind>, usize);
use antt_elab::cst::{ConDecl, Cst, Decl, DeclId, Expr, FieldDecl, Item, Mark, UseDecl, UseTree};
use antt_elab::scope::Resolution;
use antt_elab::session::{CheckOptions, LibraryChecked, ModuleOrigin, ModuleReport};
use antt_elab::token::{TokIx, Tokens};
use antt_text::digest::HashedAsStored as _;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
