






































































































































































































































































































                            "p" => true,
                            "w" => false,
                            .into(),
                            _ => return Err(format!("bad paths line: {line}")),
                            end: place(row[2])?,
                            start: place(row[1])?,
                        "bad notes line: an entry is not [name, kind, [start, end], [[[start, end], kind of note, message], …]] with known kinds and start ≤ end: {shown}"
                        "internal: a fault",
                        "is a constructor, and the row given as its data type is not the type the kernel's constructor belongs to"
                        "kind": w.kind(),
                        "module": c.module,
                        "names": c.names,
                        "span": place(c.at)?,
                        "spelling": c.spelling,
                        "the file does not say what it shows of {}",
                        "the set {name} lists {wanted}, which no row loaded before it stands for"
                        "the {called} line lists `{}`, whose report does not belong on that line",
                        "two \"quoted\" words\nand a line",
                        (own_rows.get(name).copied()).or_else(|| other(table, name))
                        .chain(d.cons.iter().map(|c| &*c.name))
                        .collect();
                        .filter(|m| may_be_listed(table, *m))
                        .iter()
                        .map(|n| json!([span(n.at), n.kind.key(), n.words()]))
                        .map(|s| &*s.name)
                        .or_else(|| other(table, wanted).filter(at_home))
                        after_a_refusal: false,
                        at: crate::span::Span {
                        d.name
                        entry["rooted"] = json!(c.rooted);
                        entry["through"] = json!(through);
                        gives,
                        let mut o = entry_json(&r.read, false)?;
                        let ways = ways.iter().map(applying).collect::<Option<_>>();
                        module,
                        names: row[0].to_string(),
                        NoteKind::Internal,
                        NoteKind::Tactic,
                        o["owner"] = json!(r.owner.as_deref());
                        Ok(o)
                        rest,
                        return None;
                        rooted: match row[3] {
                        shown.push('…');
                        Span { start: 0, end: 4 },
                        Span { start: 5, end: 6 },
                        std::sync::Arc::clone(&table.waiting(n).name),
                        table.waiting(n).sealed,
                        v.push(0)
                        waiting.name
                        ways.map(|ways| (name, Some(Spelling::OutOfReach(ways))))
                        | KernelRef::Con(_)
                        | KernelRef::Sealed(_)
                        | KernelRef::Set
                        | KernelRef::Waiting(_)
                        },
                        },
                    "a fault in antt: the header line `{}` has no key in artifact::LINE_KEYS",
                    "a written line of `{item}` that no file states: {other:?}"
                    "damaged: a place is ticket {k}, and the file has {} handle(s)",
                    "is a field, and the row given as its record is not a record type".into(),
                    "is given as field {index} of `{owner}`, which is not the field of that name"
                    "the row `{name}` says that it is an axiom, but the kernel holds a body for it, or no such definition"
                    "the row `{spelling}` denotes the module {of}, which was not loaded before this one"
                    "the {called} line does not say which axioms `{}` rests on",
                    "{kind:?} {name}"
                    "λ → ∀",
                    &*copy.read.name,
                    (_, false) => def_named(n).map(KernelRef::Def),
                    (_, true) => def_named(n).map(KernelRef::Sealed),
                    (blocks.iter().find(|it| at(it, Some(its)))).map(|it| it[0].clone())
                    (false, false) => format!("not admitted: {name}"),
                    (GlobalKind::Field { .. }, _) => def_named(n).map(KernelRef::Field),
                    (GlobalKind::Record, _) => record_named(n).map(KernelRef::Record),
                    (own_rows.get(wanted).copied())
                    (spelling.to_string(), module.to_string(), *public, None)
                    (t.item_beside(row)).map(|item| crate::incr::stable_name(table, g, item)),
                    )
                    )
                    ))
                    )));
                    ));
                    ),
                    ),
                    );
                    .collect(),
                    .collect::<Option<Vec<&str>>>()
                    .collect::<Result<_, _>>())
                    .collect::<Result<Vec<_>, String>>()
                    .collect::<Result<Vec<_>, String>>()?
                    .collect::<Result<Vec<_>, String>>()?;
                    .collect::<Result<Vec<_>, String>>()?;
                    .duration_since(std::time::UNIX_EPOCH)
                    .expect("its end")
                    .find(|&o| !src.is_char_boundary(o as usize))
                    .into(),
                    .into_iter()
                    .iter()
                    .map(str::parse)
                    .map(|(d, report)| Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "depends_on_unadmitted": d.depends_on_unadmitted, "report": report})))
                    .map(|at| lines.get(*at as usize).map(|l| l.module.as_str()))
                    .map(|g| Ok(json!({"name": g.name, "span": place(g.span)?})))
                    .map(|kind| Note::new(Span { start: 0, end: 4 }, kind, "words"))
                    .map(|n| Ok(json!({"span": place(n.at)?, "kind": n.kind.key(), "message": n.words()})))
                    .map(|r| {
                    .map_err(|why| format!("the skipped line: {why}"))?;
                    .map_err(|why| format!("the {called} line: {why}"))?;
                    .map_or(0, |d| d.as_nanos());
                    .position(|&b| b == b'\n')
                    .unwrap_or(s.start)
                    // (a field of a record that was not admitted)
                    // (it is indexed when it comes: `Table::settle`)
                    [name, "-", ref ways @ ..] if let (ways, []) = ways.as_chunks() => {
                    [name, "="] => Some((name, None)),
                    [name, text] => Some((name, Some(Spelling::Through(text.into())))),
                    _ => format!("not admitted: {name} {marks:?}"),
                    _ => None,
                    _ => return Err(format!("field {name}: its record is not a loaded record")),
                    back: e.back,
                    copy.owner.as_deref()
                    copy.read.hash,
                    copy.read.kind,
                    crate::scope::Led::ByAnItem => "item",
                    crate::scope::Led::ByName => "name",
                    d.name
                    d.sorts
                    d.sorts[own as usize].name.to_string()
                    declared.push_front(cell);
                    entries_end: shown.entries.len(),
                    entry.extend([json!(through), json!(c.rooted)]);
                    format!(
                    format!(
                    h.paths.push(crate::scope::PathRead {
                    handles.len()
                    if let Some(through) = &c.through {
                    if s.data == c.data && s.sort == con.sort => {}
                    if shown.len() < whole.len() {
                    it.to_string(),
                    json!([c.at.start, c.at.end]),
                    json!([d.name, d.kind.name(), span(d.span), notes])
                    json!(c.module),
                    json!(c.names),
                    json!(c.spelling),
                    json!(w.kind()),
                    KernelRef::Def(_)
                    kind,
                    kind,
                    let [at, kind, message] = n.as_array()?.as_slice() else {
                    let [module, rest] = [way[0], way[1]].map(str::to_string);
                    let gives = antt_text::show::Gives::read(way[2])?;
                    let kind = crate::report::NoteKind::of_key(kind.as_str()?)?;
                    let mut entry = json!({
                    let mut shown: String = whole.chars().take(120).collect();
                    let notes: Vec<Value> = (d.noted.iter())
                    let own = d.cons[c.con as usize].sort;
                    let way = |it: &antt_text::show::Applying| json!({"module": it.module, "names": it.rest, "gives": it.gives.to_string()});
                    let ways = Vec::from_iter(ways.iter().map(way));
                    let whole = d.to_string();
                    list.hash_of(crate::records::ReadKind::Scope, &waiting.name)
                    listed.map(|e| e.hash),
                    loader.looks_up_late,
                    member,
                    name: scope_name,
                    name: scope_name,
                    None => std::sync::Arc::clone(&denoted),
                    None,
                    None,
                    Note::new(
                    Note::new(
                    NoteKind::Tactic,
                    now.truncate(crate::carried::NOTHING.len());
                    Ok(entry)
                    Ok(json!({"item": item, "how": "out-of-reach", "applying": ways}))
                    Ok(json!({"item": item, "how": "through", "text": &**text}))
                    out += &made.line();
                    pad(&mut seg);
                    pad(&mut seg);
                    passes: passes_of(e.passes.as_deref(), &|name| {
                    r.kernel,
                    return Err(format!(
                    return Err(format!("bad paths line: {line}"));
                    return Err(format!("bad warnings line: {line}"));
                    return Err(format!("module {}'s table changed", line.module));
                    return Err(part_way(format!(
                    return Err(why);
                    return wrong(
                    row.public,
                    row.spelling.to_string(),
                    seg.extend((contents.len() as u32).to_le_bytes());
                    seg.extend((name.len() as u32).to_le_bytes());
                    seg.extend(*contents);
                    seg.extend(*name);
                    seg.extend(kind.to_le_bytes());
                    shown.hash_of(kind, name),
                    site,
                    site,
                    Some((
                    Some((self.seen, sets.as_deref())),
                    Some(antt_text::show::Applying {
                    Some(at) => (denoted.at(passes_of(Some(&at), &row_named)?, &own)).into(),
                    Some(KernelRef::Record(rid)) => Some((rid, index)),
                    Some(KernelRef::Unadmitted) => None,
                    Some(KernelRef::Waiting(_)) if matches!(kernel, KernelRef::Waiting(_)) => None,
                    Some(Note::new(span(at)?, kind, message.as_str()?))
                    Span { start: 10, end: 11 },
                    stated_name(&row.table).into_owned(),
                    std::sync::Arc::new(view(it, Vec::new(), &[])),
                    String::from_utf8_lossy(&line[..line.len().min(40)])
                    table.axioms.insert(d.0);
                    text_end: shown.text.len(),
                    warnings_of_json(val).ok_or_else(|| format!("bad warnings line: {line}"))?;
                    while !v.len().is_multiple_of(*align as usize) {
                    | KernelRef::Con(_)
                    | KernelRef::Sealed(_)
                    | KernelRef::Set
                    | KernelRef::Unadmitted
                    | KernelRef::Waiting(_)
                    }
                    }
                    }
                    }
                    })
                    })
                    });
                    });
                    })?,
                    };
                !["part", "antt-source-only", "why"].contains(&kind),
                "--@ antt-checked {FORMAT}\n--@ kernel k\n--@ module M\n--@ library \n--@ source {}\n--@ content c\n--@ exports o w\n--@ interface {{\"globals\":[]}}\n--@ reaches \n--@ imports-written \n--@ declarations 0\n--@ limits steps 1 bytes 1 nodes 1\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n--@ reads incomplete\n--@ items 0\n",
                "--@ kernel k\n--@ source s\n",
                "--@ reads complete 2 ".to_string(),
                "--@ reads complete 3 ".to_string(),
                "--@ source s\n--@ kernel k\n",
                "--@ stands 0 1\n",
                "--@ unused 2147483649 2147483649\n",
                "`{}` would now be printed differently in what this file keeps of the module's reports: a library's dependencies, a `mod` line, an import or what another library passes on has changed",
                "a declaration site of {} before the slice's origin — a caller's mistake",
                "a field of the variable `{}` would now be printed differently, because the project's dependencies or mounts have changed",
                "a tactic's row is listed among a module's exports by Rust code: no file declares one"
                "checked by {}, this is {}",
                "damaged: a place is ticket 1, and the file has 0 handle(s)",
                "damaged: a stands line names a line that the file does not have",
                "definition",
                "derived definitions are given for sort {} of a declaration with {} sort(s)",
                "derived definitions of {}: `ap` lists constructors {:?} but `tails` lists {:?}",
                "f".into(),
                "format": FORMAT,
                "g".into(),
                "import {} not loaded from an artifact",
                "interface: a row describes `{}`, which was admitted before this module was loaded: a module's file describes only its own items",
                "its artifact holds {n} declaration(s) with holes, admitted by their signatures, which only a run that allows holes takes"
                "kernel": kernel,
                "kernel_parts": kernel_parts(kernel),
                "kind": "source-only",
                "lib.X" => x,
                "lib.Y" => y,
                "module lib.Y, which this module looked at, has no usable cached file in this run"
                "module {module} stands in an order and has no line: a writer bug"
                "of `{sort}`, `set_by_fields` and `NoConfusion` are not both given"
                "of the derived definitions {} of `{sort}` some are given and some are not",
                "projection",
                "projection",
                "runs of ids are added from the lowest up"
                "s".repeat(padding)
                "sealed constant",
                "sha256:00",
                "sha256:00",
                "something that it read has changed: {which} reads differently"
                "source": source,
                "stands for the kernel's {what} `{kernel}`, not `{full}`"
                "T".into(),
                "the declaration site of {} ({}, counted from byte {} of the source, or from its ticket {}) is no range of the source text (past its end, inside a character, ending before it begins, or not a byte count) and no ticket of the module's",
                "the derived definition `{sort}.{suffix}` is given as `{}`",
                "the holes line lists `a`, whose report does not belong on that line",
                "the module's items admit no dependency order (a cycle in their mentions)".into(),
                "the notes, unused, warnings or tactics line has a position at byte {o}, which is no position in the module's source"
                "the reads line announces 3 read(s), the blob holds 2",
                "the row `{}` stands for a kernel item that an earlier row stands for",
                "the skipped line: a skipped declaration's report is not in this build's form, or holds a position that is none of the module's source",
                "why": why,
                "written_by_this_build": written_by_this_build,
                "{align}"
                "{kind}"
                "{padding}"
                "{padding}"
                "{padding}"
                "{padding}"
                "{refused}"
                "{SOURCE_ONLY_MARK} {FORMAT}\n--@ {line}\n--@ kernel k\n--@ source s\n--@ why w\n"
                "{}",
                "{}: {}",
                && matches!(
                &[b"ITEMS", &shows[..], &reads[..]].concat(),
                &def.ok_or_else(|| absent("sealed constant"))?.name,
                &f,
                &f,
                &g.def(d).ok_or_else(|| absent("definition"))?.name,
                &g.def(d).ok_or_else(|| absent("definition"))?.name,
                &global,
                &interface,
                &lines.replace(&from, &to),
                &mut Default::default(),
                &prefix,
                &scope_name,
                &self.module,
                &waits_for(n).ok_or_else(|| absent("definition"))?.0,
                &|n| {
                &|o| table.filled(o).cloned(),
                (
                (
                (
                (
                (format!("src-{sources}.{this}"), Some(why))
                (h.saw).push(SeenLine::parse(val).ok_or_else(|| format!("bad {key} line: {line}"))?)
                (kind, at, spelling, module, names, Some(through))
                (line.strip_prefix(b"--@ ")).and_then(|rest| rest.split(|&b| b == b' ').next());
                (None, None, false, None),
                (NoteKind::ALL.into_iter())
                (r.kind, r.name, r.hash, r.owner),
                (reads.iter())
                (reports.into_iter().zip(written))
                (row.iter())
                (table.assumed).insert(d.0, (Some(prefix.clone()), name.clone()));
                (val.split_ascii_whitespace()
                )
                )
                )
                )
                )
                )
                )),
                )),
                ));
                ));
                ));
                ),
                );
                );
                )],
                + 1;
                + bytes[at..]
                ..noted[1].clone()
                ..one.clone()
                ..one.clone()
                ..one.clone()
                ..Spelled::default()
                ..Spelled::default()
                ..Spelled::default()
                ..Spelled::default()
                ..Spelled::default()
                ..view("lib.M", Vec::new(), &[])
                .all(|m| !own(m) || placed.contains(m) || m == it)
                .and_then(|()| one_each.take(gl))
                .any(|it| it == spelling)
                .as_bytes(),
                .beside_a_child
                .chain([serde_json::json!({"name": "g"})])
                .collect()
                .collect(),
                .collect(),
                .collect();
                .collect::<Option<Vec<_>>>()?;
                .collect::<Result<Vec<_>, _>>()
                .concat()
                .contains("announces 3")
                .contains("bad reads line")
                .contains("claims 9 bytes")
                .contains("does not list the module's reads")
                .contains("lib.Y.stale reads differently")
                .contains("module lib.X's table changed")
                .contains("module lib.X's table changed")
                .contains("the source changed")
                .contains("X.stale reads differently")
                .expect("the line");
                .filter(|o| o.kind == GlobalKind::Record)
                .find(|l| l.starts_with(key.as_bytes()))
                .find(|r| r.name == "lib.X.stale")
                .flatten()
                .is_err()
                .is_some_and(|why| why.contains("lib.Y"))
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .map(crate::span::Relative::json)
                .map(|(spelling, module, public)| {
                .map(|at| place(*at))
                .map(|d| {
                .map(|it| crate::by_need::Apart::of(it, header.kernel_items(bytes))),
                .map(|l| json!({"module": l.module, "tables": two(l.tables.each_ref().map(Option::as_deref))}))
                .map(|n| {
                .map(|o| (o.name, o.kernel))
                .map(|r| r.name.to_string())
                .map(|s| serde_json::json!({"name": "f", "span": s}))
                .map_err(unfit)?;
                .map_err(|e| e.to_string())?;
                .map_err(|e| format!("bad stands line: {e}"))?,
                .ok_or_else(|| absent("constructor"))?;
                .ok_or_else(|| absent("sort"))?;
                .push(AskedOutside::parse(val).ok_or_else(|| format!("bad asked line: {line}"))?),
                .then(|| name.rsplit_once('.').expect("a dot").0.into()),
                .unwrap_err()
                .unwrap_err()
                .unwrap_err()
                .unwrap_err()
                .unwrap_err()
                .unwrap_err()
                .unwrap_err()
                .unwrap_err()
                .unwrap_err()
                .valid_for(&g, "sha256:00", all, true, |_| true, exp, stale)
                // (one line, of four words for each name)
                // (the bare word says that the module was a part, and that this view of it was not taken)
                // (the decoder gives one report for each entry of the line, in its order)
                [s.start, s.end]
                ],
                ];
                _ => g.lookup(n).is_some(),
                _ => None,
                _ => own.runs[kind].push(id..id + 1),
                _ => panic!("{m} is on no line"),
                _ => {
                all.entry(path).or_default().3.push(hidden);
                antt_text::Item::Data(x) => Some((*x, session.data_sig(*x)?.clone())),
                ap.keys().collect::<Vec<_>>(),
                assert!(place < reads.names(), "{owner}");
                assert_eq!(
                assert_eq!(*places.entry(owner).or_insert(place), place, "{owner}");
                assert_eq!(shown.hash_of(ReadKind::Scope, text), hash, "{text}");
                con: *con,
                continue;
                continue;
                crate::elab::error::ElabError::of_a_name_that_was_not_admitted(mention, "r", 0),
                crate::names::shown(held)
                crate::names::shown(name)
                crate::scope::HeaderWarning::Covered(c) => {
                data: data_named(data)?,
                data: data_named(data)?,
                decl(d).ok_or_else(|| {
                decl.sorts.len()
                declarations: header.declarations,
                DeclKind::Data,
                DeclKind::Definition,
                DeclKind::Definition,
                DeclReport::new("s".to_string(), DeclKind::Definition, at(21, 24), rejected);
                def.map_or("(nothing the kernel holds)", |d| &d.name)
                Default::default(),
                definition(table, n, false)?
                e.definition.as_deref().unwrap_or("an item"),
                e.message
                Equal => return Some(at),
                Err("damaged: the header states more bytes than the file has".to_string())
                Err(says.to_string())
                exp,
                exp,
                exports,
                f.extend(seg);
                f[ph + 32..ph + 40].copy_from_slice(&(seg.len() as u64).to_le_bytes());
                f[ph + 48..ph + 56].copy_from_slice(&align.to_le_bytes());
                f[ph + 8..ph + 16].copy_from_slice(&at.to_le_bytes());
                f[ph..ph + 4].copy_from_slice(&4u32.to_le_bytes());
                false => crate::records::NAME_FREE,
                false,
                false,
                false,
                false,
                false,
                false,
                false,
                false,
                false,
                false,
                false,
                file,
                for (name, kind, contents) in *notes {
                for made in pairs {
                for row in words.chunks(4) {
                format!(
                format!(
                format!("--@ holes {axioms}\n--@ axioms {holes}\n"),
                format!("--@ holes {holes}\n--@ axioms {axioms}\n"),
                format!("--@ skipped {axioms}\n"),
                format!("--@ skipped {skipped}\n"),
                format!("constructor of {own}")
                format!("the row `{spelling}` denotes {wanted}, which no row loaded before this module stands for")
                format!("{:?}", alone.0),
                format!("{:?}", joined.expect("it parses")),
                format!("{:?}", parsed.0),
                format!("{:?}", parsed.0),
                format!("{sealed:?}"),
                format!("{whole:?}"),
                found: Default::default(),
                g,
                g.record(r).ok_or_else(|| absent("record"))?.fields,
                g.terms(),
                gl.name
                gl.name
                GlobalKind::Record => g.lookup_data(n).is_some(),
                globals,
                globals,
                Greater => (to, with_upper) = (at, same),
                gv["name"], gv["span"], origin.byte, origin.ticket
                h.bytes(&[1, u8::from(*public)]);
                h.bytes(module.as_bytes());
                h.tactic_calls = Some(read);
                h.warnings =
                h.written.push((name.to_string(), way));
                hash: antt_text::hash::Digest([7; 32]),
                hash: header.content.clone(),
                header.json(mark.as_bytes()),
                Header::parse(&file).expect("a header").json(&file),
                Header::parse(short).err(),
                hidden: true,
                home: stated,
                if !h.warnings.is_empty() {
                if !words.len().is_multiple_of(4) || !h.paths.is_empty() {
                if axiom {
                if let (Some(crate::carried::NOTHING), Some(now)) = (seen.as_deref(), &mut now) {
                if let Some(d) = reports.iter().find(|d| !is_one(d)) {
                if let Some(through) = &c.through {
                if let Some(why) = misfit(scope_globals.get(cell.id()), &row) {
                if now != *seen {
                index,
                index,
                it.gives.iter().for_each(|it| row["gives"] = json!(it));
                item,
                ItemRef::Data(x) => (1, x.0),
                ItemRef::Data(x) => Box::new(g.data(x).into_iter().flat_map(|d| {
                ItemRef::Def(d) => (0, d.0),
                ItemRef::Def(d) => Box::new(g.def(d).map(|x| &*x.name).into_iter()),
                ItemRef::Record(r) => (2, r.0),
                ItemRef::Record(r) => Box::new(g.record(r).map(|x| &*x.name).into_iter()),
                items,
                json!(row.data),
                json!({"declaration": it.declaration, "tactic": it.tactic, "in_an_abstract_body": it.in_an_abstract_body, "span": place(it.at)?}),
                json!({"format": FORMAT, "kind": "source-only", "kernel": "k", "kernel_parts": null, "written_by_this_build": false, "source": "s", "why": "w"})
                json!({"kind": "begins", "name": name, "answer": does})
                json!({"kind": "below", "name": whole, "answer": below})
                json!({"kind": "body", "name": "l.A.x", "hash": hex}),
                json!({"kind": "brought", "name": "l.A.x", "hash": hex}),
                json!({"kind": "con-shared", "sort": "l.A.ℕ", "constructor": "zero", "hash": hex}),
                json!({"kind": "covered", "name": whole, "answer": is})
                json!({"kind": "header-brings", "name": "x", "answer": false}),
                json!({"kind": "interface", "name": "l.A.x", "hash": hex}),
                json!({"kind": "means", "name": path, "answer": meant})
                json!({"kind": "module-named", "name": "l", "answer": true}),
                json!({"kind": "mounted", "name": child, "answer": it})
                json!({"kind": "name-taken", "name": "l.A.x", "answer": false}),
                json!({"kind": "name-taken", "name": "l.A.x", "answer": true}),
                json!({"kind": "named", "view": "all", "spelling": "", "hash": hex}),
                json!({"kind": "named", "view": "all", "spelling": "x", "hash": null}),
                json!({"kind": "named", "view": "pub", "spelling": "x", "hash": hex}),
                json!({"kind": "scope", "name": "l.A.x", "hash": hex}),
                json!({"kind": "standing", "names": ["l.A.x", "l.A.y"]}),
                json!({"kind": "standing", "names": ["l.A.x"], "place": 5}),
                json!({"kind": "written", "name": whole, "answer": path})
                kernel,
                kernel_id()
                KernelRef::Def(_)
                kind,
                later.extend(waits.then(|| (at, e.name.clone(), e.home)));
                Less => (from, with_lower) = (at + 1, same),
                let (name, marks) = (table.stable_name(g, global), (row.pattern, row.instance));
                let (name, module) = it.whole()?;
                let (name, way) = read.ok_or_else(|| format!("bad written line: {line}"))?;
                let applying = |way: &[&str; 3]| {
                let at = f.len() as u64;
                let at_home = |m: &GlobalId| home_of_row(table, *m, wanted) == e.home;
                let by = match w.by {
                let goals = (d.goals.iter())
                let hash = listed(at).then_some(antt_text::hash::Digest([at as u8; 32]));
                let line = line.as_ref().ok_or_else(|| format!("no {called} line"))?;
                let listed = list.iter().find(|e| e.kind == kind && &*e.name == name);
                let member = (waits.then_some(GlobalId(u32::MAX)).or_else(now)).ok_or_else(|| {
                let mut entry = vec![
                let mut now = table_of(&line.module, whole);
                let mut row = json!({"spelling": it.spelling, "name": &**name, "pub": it.public, "module": module});
                let mut seg = Vec::new();
                let name = named_read(view.whole, &stated_spelling(t, spelling));
                let notes = (d.noted.iter())
                let now = std::time::SystemTime::now()
                let now = || {
                let own = g.data(c.data).map(own).unwrap_or_default();
                let own = |d: &antt_terms::data::DataDecl| {
                let pad = |v: &mut Vec<u8>| {
                let ph = 64 + 56 * (1 + i);
                let place = |w: &str| w.parse::<u32>().map_err(|e| format!("bad paths line: {e}"));
                let read = match val.split(' ').collect::<Vec<_>>()[..] {
                let read = read.ok_or_else(|| format!("bad tactics line: {line}"))?;
                let read = TacticCall::read(val).filter(|_| h.tactic_calls.is_none());
                let reports = crate::incr::reuse::decode_reports_unplaced(line)
                let reports = crate::incr::reuse::decode_skipped_unplaced(line)
                let row = GlobalEntry {
                let row = scope_globals.push(GlobalEntry {
                let says = spelled(table, g, t, spelling).hash();
                let shown = |list: &std::sync::Arc<Shown>| {
                let Some(hash) = self.shows.as_ref().and_then(shown) else {
                let this = format!("unidentified-{}-{now}", std::process::id());
                let through = (text(through)?, rooted.as_bool()?);
                let waits = hash.is_some() && is_for_later(e, module);
                let wanted = &*e.name;
                let words: Vec<&str> = val.split_ascii_whitespace().collect();
                let written = line.0.as_array().cloned().unwrap_or_default();
                let written = line.0.as_array().cloned().unwrap_or_default();
                line.module
                match marks {
                match table.filled(record).map(|g| g.kernel) {
                met,
                met.push((&row.table, false));
                module,
                module: Some(("lib.M.x".into(), false)),
                module: Some(("lib.M.x".into(), true)),
                module: Some(("lib.N".into(), true)),
                name.trim_end_matches('.')
                name: n.into(),
                name: name.into(),
                named(d, suffix.to_string())?;
                names: vec![changed],
                names: vec![other, row],
                names: vec![row.clone(), other.clone()],
                None => Err(format!(
                None => Ok(json!({"item": item, "how": "by-that-name"})),
                None => scope_globals.derived_for.remove(&key),
                None => table.derived.remove(&key),
                None => table.fields.remove(&key),
                None => table_of(&of),
                None,
                None,
                None,
                None,
                none,
                Note::new(at(15, 16), NoteKind::Internal, "more"),
                Note::new(ticket, NoteKind::Tactic, "words"),
                noted: Vec::new(),
                notes: header.notes.clone().unwrap_or_default(),
                notes: Vec::new(),
                of,
                of: (wanted, bytes, FileId(k as u32 + 1)),
                Ok(crate::elab::SetEntry {
                Ok(json!({"bytes": [at.start, at.end]}))
                Ok(json!({"module": &*w.module, "span": place(w.at)?, "by": by}))
                Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "goals": goals, "report": report}))
                Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "notes": notes}))
                Ok(reports.into_iter().zip(written).collect::<Vec<_>>())
                origin,
                out.push(*it);
                own = Some(content.trim_end().to_string());
                own = Some(content.trim_end().to_string());
                parsed.clone().with_the_rest(short).err(),
                placed.insert(*it);
                public,
                public: public || !path.is_empty(),
                reach,
                read(file(&[(align, &notes)])).as_deref(),
                read(ReadKind::Body, "l.A.x", h),
                read(ReadKind::Brought, "l.A.x", h),
                read(ReadKind::ConShared, "l.A.ℕ zero", h),
                read(ReadKind::HeaderBrings, "x", NAME_FREE),
                read(ReadKind::Iface, "l.A.x", h),
                read(ReadKind::ModuleNamed, "l", NAME_TAKEN),
                read(ReadKind::Named, &named_read(false, "x"), h),
                read(ReadKind::Named, &named_read(true, ""), h),
                read(ReadKind::Named, &named_read(true, "x"), NAME_FREE),
                read(ReadKind::NameTaken, "l.A.x", NAME_FREE),
                read(ReadKind::NameTaken, "l.A.x", NAME_TAKEN),
                read(ReadKind::Scope, "l.A.x", h),
                read(ReadKind::Standing, "l.A.x l.A.y", NAME_TAKEN),
                read(ReadKind::Standing, "l.A.x", place),
                read(ReadKind::Standing, "l.M.x", antt_text::digest::rank_read(2)),
                refused.starts_with("damaged: an entry of the kind "),
                return Err("damaged: a source-only mark is four lines, which state the format, the kernel, the source and why, and this is not".into());
                return Err(damaged());
                return Err(damaged());
                return Err(damaged());
                return Err(format!(
                return Err(format!(
                return Err(format!("two rows stand for {n}"));
                return list != b"[]";
                return match (kind, sealed) {
                return None;
                return Some([&modules[..modules.len() - rest.len()], interface, items]);
                return wrong(
                return wrong("is a field that is not named after a record type".into());
                return wrong("is of one kind and the kernel item it stands for of another".into());
                return wrong(format!(
                return wrong(format!("is not named after its record `{owner}`"));
                row
                row,
                row: gid(at)?,
                runs.last().is_none_or(|run| run.end <= from),
                runs.push(from..to);
                scope,
                scope_globals,
                sd.sort.sort,
                sealed,
                self.file,
                self.kernel,
                self.rows.unwrap_or_else(again),
                show(ReadKind::Named, name.into(), says);
                shown.entries.len();
                shown.names.push(ShownName {
                shown.text.extend_from_slice(entry.name.as_bytes());
                Some("abcd01"),
                Some((GlobalKind::Sort, KernelRef::Sort(s)))
                Some((home, its)) => table_of(home).map(|it| it.block_for_a_row(its, public)),
                Some((home, its)) if home == module => {
                Some(handle) => Ok(json!({"handle": handle.0})),
                Some(other) => Err(format!(
                Some(row)
                Some(run) if run.end == id => run.end += 1,
                Some(Spelling::OutOfReach(ways)) => {
                Some(Spelling::Through(text)) => {
                Some(v) => scope_globals.derived_for.insert(key, v),
                Some(v) => table.derived.insert(key, v),
                Some(v) => table.fields.insert(key, v),
                sort: *sort,
                Span { start: 0, end: 4 },
                Span { start: 10, end: 11 },
                Span { start: 5, end: 6 },
                span: Span { start, end },
                spelling,
                spelling: Unmarked::of(&apart(spelling).1).kept(),
                stale
                stale
                stated_format(none),
                String::from_utf8_lossy(none)
                table,
                table,
                table.fill(cell, global)
                table.its_hash_is(waiting.row, hash);
                table.push_aligned(row, global);
                table: match taken_at? {
                table_of,
                table_of,
                tails.keys().collect::<Vec<_>>()
                takes: vec!["takes 1 passes 0".into()],
                texts.push(format!("{}{letter}", texts[from]));
                trio.map(|(_, s)| s).join(", ")
                true => crate::records::NAME_NOT_CARRIED,
                true,
                true,
                true,
                true,
                true,
                u.fields.push((key, was));
                Value::Array(entry)
                vec![
                vec![Note::new(
                w == format!("--@ {kind}\n").as_bytes() || w == format!("--@ {kind} ").as_bytes()
                without("lib.X"),
                without("lib.Y"),
                {"item": "l.A.x", "how": "by-that-name"},
                {"item": "l.A.y", "how": "out-of-reach", "applying": [{"module": "l.F", "names": "U.y", "gives": "1:1,0+1"}]},
                {"item": "l.A.z", "how": "through", "text": "face.S.z"},
                {"kind": "begins", "name": "a", "answer": true},
                {"kind": "begins", "name": "b", "answer": false},
                {"kind": "below", "name": "l.y", "answer": "d"},
                {"kind": "below", "name": "l.z", "answer": null},
                {"kind": "body", "name": "l.A.x", "hash": hex, "owner": "l.A"},
                {"kind": "covered", "name": "l.y", "answer": true},
                {"kind": "covered", "name": "l.z", "answer": false},
                {"kind": "CoveredName", "span": {"bytes": [17, 18]}, "spelling": "s", "module": "l.A", "names": ["x", "y"]},
                {"kind": "CoveredName", "span": {"bytes": [19, 20]}, "spelling": "Q.s", "module": "l.A", "names": ["x"], "through": "l.Q", "rooted": true},
                {"kind": "given", "name": "g", "answer": true},
                {"kind": "given", "name": "h", "answer": false},
                {"kind": "given", "name": null, "answer": true},
                {"kind": "means", "name": "m.x", "answer": "l.x"},
                {"kind": "means", "name": "n.x", "answer": null},
                {"kind": "module-named", "name": "l", "answer": true, "owner": null},
                {"kind": "mounted", "name": "l.M.c", "answer": "d"},
                {"kind": "scope", "name": "l.M.x", "hash": hex},
                {"kind": "standing", "names": ["l.M.x"], "place": 2},
                {"kind": "written", "name": "l.x", "answer": "m.x"},
                {"module": "l.A", "span": {"bytes": [1, 2]}, "by": "name"},
                {"module": "l.A", "tables": {"pub": "sha256:aa", "all": null}},
                {"module": "l.B", "span": {"bytes": [3, 4]}, "by": "item"},
                {"module": "l.B", "tables": {"pub": null, "all": "sha256:bb"}},
                {"span": {"bytes": [15, 16]}, "kind": "internal", "message": "more"},
                {"span": {"handle": 71}, "kind": "tactic", "message": "words"},
                {"steps": 1, "memory_bytes": 2, "memory_bytes_alone": false, "arena_nodes": 3},
                {"steps": 4, "memory_bytes": 5, "memory_bytes_alone": false, "arena_nodes": 6},
                {"written": "A.x", "span": {"bytes": [5, 6]}, "rooted": false},
                {"written": "B.y", "span": {"bytes": [7, 8]}, "rooted": true},
                |_| true,
                |_| true,
                || *ts.name_str(ts.field(fields, index as usize).0) != *field
                || r.instance
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                })
                })
                })
                })
                })),
                });
                });
                })?;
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
             --@ exports sha256:pub sha256:all\n--@ shows {}\n--@ import l.A sha256:aa -\n--@ import l.B - sha256:bb\n--@ saw l.C - -\n--@ stands 2 0\n--@ stands 1 2\n\
             --@ imports-written A B\n--@ not-had C D..E\n--@ asked means m.x l.x\n--@ asked means-nothing n.x\n--@ asked mounted l.M.c d\n--@ asked written l.x m.x\n--@ asked below l.y d\n--@ asked below-nothing l.z\n--@ asked covered l.y\n--@ asked not-covered l.z\n--@ asked given g\n--@ asked not-given h\n--@ asked some-given\n--@ asked begins a\n--@ asked begins-not b\n--@ declarations 4\n--@ limits steps 1 bytes 2 nodes 3\n--@ limits steps 4 bytes 5 nodes 6\n--@ natives nat char\n\
             --@ interface {{\"globals\":{rows}}}\n--@ reads complete 2 {}\n--@ items 3\n--@ directory 2\n",
             --@ walked l.A 1 2 n l.B 3 4 i\n--@ paths A.x 5 6 w B.y 7 8 p\n--@ unused 9 10\n--@ warnings [[\"CoveredName\",[17,18],\"s\",\"l.A\",[\"x\",\"y\"]],[\"CoveredName\",[19,20],\"Q.s\",\"l.A\",[\"x\"],\"l.Q\",true]]\n--@ tactics [[\"f\",\"Prim.simp\",true,25,26]]\n--@ handles 70 71\n--@ holes {holes}\n--@ axioms {axioms}\n--@ rests-on [[\"l.A\",\"given\"]]\n--@ skipped {skipped}\n--@ refused [\"r\"]\n{notes}\
             --@ written l.A.x =\n--@ written l.A.y - l.F U.y 1:1,0+1\n--@ written l.A.z face.S.z\n--@ passes pub item s l.A.x\n--@ passes own module t l.B\n--@ applies pub module U l.A 2:=\n--@ covers own Q.x\n--@ reaches Prim l\n--@ unowned\n--@ over-parts\n\
            != Ok(&directory)
            !h.order_holds(&ranks(Some(3), None)),
            !h.order_holds(&ranks(Some(3), Some(3))),
            !matches!(r.kind, GlobalKind::Record | GlobalKind::Field { .. })
            !self.lines_gone,
            "",
            "--@ antt-checked {FORMAT}\n--@ kernel antt-checked-{FORMAT}/1.2.3/src-ab.bid-cd\n--@ module l.M\n--@ library l\n--@ source sha256:src\n--@ content {content}\n\
            "--@ antt-checked {FORMAT}\n--@ kernel k\n--@ module l.M\n--@ library l\n--@ source s\n{more}--@ content {}\n--@ exports o w\n--@ shows {}\n--@ interface {{\"globals\":[]}}\n--@ reaches \n--@ imports-written \n--@ declarations 0\n--@ limits steps 1 bytes 2 nodes 3\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n--@ reads complete 0 {}\n--@ items 0\n",
            "--@ antt-checked {FORMAT}\n--@ kernel k\n--@ module M\n--@ library \n--@ source s\n--@ content c\n--@ exports o w\n--@ interface {{\"globals\":[]}}\n--@ reaches \n--@ imports-written \n--@ declarations 0\n--@ limits steps 1 bytes 1 nodes 1\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n--@ reads incomplete\n--@ items 0\n"
            "--@ antt-checked {FORMAT}\n--@ kernel k\n--@ module M\n--@ library \n--@ source s\n--@ content {}\n--@ exports o w\n--@ shows {}\n--@ interface {{\"globals\":[]}}\n--@ reaches \n--@ imports-written \n--@ declarations 0\n--@ limits steps 1 bytes 1 nodes 1\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n--@ reads incomplete\n--@ items 0\n",
            "--@ antt-checked {FORMAT}\n--@ kernel {}\n--@ module lib.M\n--@ library lib\n--@ source sha256:00\n--@ content {OWN}\n--@ exports {OWN} {OWN}\n--@ shows 0\n--@ import lib.X {EXP} -\n--@ saw lib.Y - -\n--@ stands 1 0\n--@ reaches Prim lib\n--@ imports-written X\n--@ declarations 1\n--@ limits steps 10000000 bytes 8589934592 nodes 536870912\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n--@ notes []\n{reads_line}--@ head sha256:ff\n--@ digest sha256:ff\n--@ body {}\n",
            "--@ notes [[\"T\",\"data\",[5,-1],[]]]\n",
            "--@ notes [[\"T\",\"data\",[5,6],[[[5,6],7]]]]\n",
            "--@ notes [[\"T\",\"data\",[5,6],[[[5,6],\"remark\",\"words\"]]]]\n",
            "--@ notes [[\"T\",\"data\",[5,6],[[[5,6],\"tactic\",7]]]]\n",
            "--@ notes [[\"T\",\"data\",[5,6],[[[5,6],\"words\"]]]]\n",
            "--@ notes [[\"T\",\"data\",[5,6]]]\n",
            "--@ notes [[\"T\",\"data\",[6,5],[]]]\n",
            "--@ notes [[\"T\",\"datum\",[5,6],[]]]\n",
            "--@ notes {}\n",
            "--@ notes {}\n",
            "--@ reads incomplete\n",
            "`belows` is given for the first sort of a `mutual` signature and for no other; the entry of `{sort}` differs"
            "a fault in antt: a line of a checked file's head was asked for after it was let go"
            "a module that the run does not know"
            "an interface row points at global {i} but only {count} are being entered"
            "an item of the module is named `{stray}`, not under `{own_prefix}` — a writer bug"
            "an item of the written artifact was refused by the kernel: {}: {}",
            "antt-appendvec,antt-bytes,antt-elab,antt-formats,antt-ide,antt-judge,antt-matches,antt-refiner,antt-tactics,antt-terms,antt-text,antt-tree,antt-values",
            "antt-checked-42/0.1.0/lib-ab.bid-cd",
            "antt-checked-x/0.1.0/src-ab.bid-cd",
            "applies": [{"spelling": "U", "name": "l.A", "pub": true, "module": true, "gives": "2:="}],
            "asked" => (h.asked)
            "asked": [
            "axioms" => said[4] = val.to_string(),
            "axioms": [{"name": "a", "kind": "definition", "span": {"bytes": [11, 12]}, "report": axioms[0]}],
            "axioms": axioms,
            "content": as_the_file_states(content),
            "content": content,
            "covers": [{"text": "Q.x", "pub": false}],
            "damaged: an entry of the kind {kind} has the name `{}` and the hash {hash}",
            "declarations": 4,
            "declarations": declarations,
            "digest": digest,
            "digest": sum("--@ digest "),
            "directory": directory,
            "format": FORMAT,
            "format": FORMAT,
            "handles" => said[3] = val.to_string(),
            "handles": [70, 71],
            "handles": handles.iter().map(|h| h.0).collect::<Vec<_>>(),
            "head": head.as_ref().map(|(sum, _)| sum),
            "head": sum("--@ head "),
            "header": body_start,
            "header_warnings": [
            "header_warnings": warnings,
            "holds": [{"name": "D", "kind": "data", "pub": false}],
            "holes" if val != "[]" && !with_holes => return None,
            "holes" if val != "[]" => said[7] = val.to_string(),
            "holes": [{"name": "h", "kind": "definition", "span": {"bytes": [11, 12]}, "goals": [], "report": holes[0]}],
            "holes": holes,
            "imports": [
            "imports": seen(imports),
            "imports_written": ["A", "B"],
            "imports_written": imports_written,
            "interface": interface,
            "interface": {"globals": rows},
            "interface: a row describes `{}`, which was admitted before this module was loaded: a module's file describes only its own items",
            "is entered in scope under another name, `{scope_name}`"
            "items": 3,
            "items": items,
            "items": items_body.len(),
            "items_sha256": "sha256:29880ed052f699700a5e91a7af3506ba233bd4f6bd20fe42625f94b49460c5ba",
            "items_sha256": format!("sha256:{}", plain.finish().to_hex()),
            "its artifact needs the native extension `{x}`, which this run has not enabled"
            "its artifact states limits of {}; and this run's, {}, fit none of them",
            "its items or its directory are not cut out of the file as they were put in".into(),
            "its lines state {} declaration(s) with holes or axioms, and its body holds {} definition(s) with no body, or others: {stated:?} against {held:?}",
            "its list of what the module shows does not read back".into(),
            "its notes line does not read back as the module's notes".into(),
            "its written, passes, applies, covers or asked lines do not read back".into(),
            "k",
            "kernel": format!("antt-checked-{FORMAT}/1.2.3/src-ab.bid-cd"),
            "kernel": kernel,
            "kernel_parts": kernel_parts(kernel),
            "kernel_parts": {"format": FORMAT, "version": "1.2.3", "src": "ab", "bid": "cd"},
            "kind": "module",
            "kind": if whole { "module" } else { "part" },
            "library": "l",
            "library": library,
            "made_under": [
            "made_under": made_under.iter().map(|m| json!({"steps": m.steps, "memory_bytes": m.bytes, "memory_bytes_alone": m.bytes_alone, "arena_nodes": m.nodes})).collect::<Vec<_>>(),
            "module": "l.M",
            "module": module,
            "n".to_string(),
            "names": [],
            "natives": ["nat", "char"],
            "natives": natives,
            "no retained signature for data declaration {n} — a writer bug"
            "not-had" => h.not_had = val.split_ascii_whitespace().map(String::from).collect(),
            "not_had": ["C", "D..E"],
            "notes" => h.notes = Some(NotedDecl::parse_line(val)?),
            "notes" => said[0] = val.to_string(),
            "notes" if h.notes.is_some() => return Err("two notes lines".into()),
            "notes": [{"name": "n", "kind": "data", "span": {"bytes": [13, 14]}, "notes": [
            "notes": notes,
            "one number for two"
            "other numbers, the same order"
            "over_parts": over_parts,
            "over_parts": true,
            "part": null,
            "part": part,
            "passes": [{"spelling": "s", "name": "l.A.x", "pub": true, "module": false}, {"spelling": "t", "name": "l.B", "pub": false, "module": true}],
            "paths" => {
            "paths": [
            "paths": paths,
            "reaches" => h.reaches = val.split_ascii_whitespace().map(String::from).collect(),
            "reaches": ["Prim", "l"],
            "reaches": reaches,
            "reads complete 1 18446744073709551615",
            "reads": [
            "reads": reads,
            "reads": reads_section.bytes(),
            "refused_declarations": ["r"],
            "rests-on" => said[5] = val.to_string(),
            "rests_on": [{"module": "l.A", "name": "given"}],
            "rests_on": rests_on.iter().flatten().map(|a| json!({"module": a.module, "name": a.name})).collect::<Vec<_>>(),
            "saw" => {
            "saw": [{"module": "l.C", "tables": {"pub": null, "all": null}}],
            "saw": seen(saw),
            "seal": seal,
            "seal": sum("--@ seal "),
            "sections": sections,
            "sections": {"header": header.body_start, "items": 5, "directory": 2, "shows": shows.len(), "reads": reads.len()},
            "shows 18446744073709551615",
            "shows": [
            "shows": shows,
            "shows": shows_bytes,
            "skipped" => said[6] = val.to_string(),
            "skipped_declarations": [{"name": "s", "kind": "definition", "span": {"bytes": [21, 24]}, "depends_on_unadmitted": ["r"], "report": skipped[0]}],
            "source": "sha256:src",
            "source": whole.then_some(source),
            "stands" => h.stands.push(
            "stands": [["l.C", "l.A"], ["l.B", "l.C"]],
            "stands": stands,
            "tables": whole.then(|| two(tables.each_ref().map(|t| Some(t.as_str())))),
            "tables": {"pub": "sha256:pub", "all": "sha256:all"},
            "tactic_calls": [{"declaration": "f", "tactic": "Prim.simp", "in_an_abstract_body": true, "span": {"bytes": [25, 26]}}],
            "tactics" => said[9] = val.to_string(),
            "tactics" => {
            "the crates build.rs hashed: this crate and its workspace dependencies, transitively, by the manifests"
            "the group declared `{name}` as {:?}, and the record's row says {:?}",
            "the group declared `{name}` at bytes {}..{}, and the record's row says {}..{}",
            "the group declared {} names and its record has only {count} rows",
            "the group declared {} names and its record has only {} rows",
            "the module's own content hash stays"
            "the row `{name}` does not stand for the kernel's item of that name and kind"
            "the row `{}` stands for a {what} the kernel does not hold",
            "the tables' hashes stay"
            "the {called} line lists `{}`, whose report does not belong on that line",
            "unowned" => h.unowned = true,
            "unowned": true,
            "unowned": unowned,
            "unused" => said[1] = val.to_string(),
            "unused_use": [{"bytes": [9, 10]}],
            "unused_use": places(unused)?,
            "walked": [
            "walked": walked,
            "warnings" => said[2] = val.to_string(),
            "warnings" => {
            "what it reaches was brought up to date"
            "where its module's checked file is loaded, `{}` would get another place in the unfolding order than it has here",
            "where the group declared `{name}`, the record has the row of `{}`",
            "written" => {
            "written": [
            "written": written,
            "written_by_this_build": false,
            "written_by_this_build": written_by_this_build,
            "{:?}",
            "{e}"
            "{stamp}"
            "{stamp}"
            && !(of.contains(' ') || spelling.contains('@'))
            && !antt_text::atoms::has_a_hole(spelling)
            && !matches!(kind, GlobalKind::Record | GlobalKind::Field { .. })
            && !rows
            && let Some(set) = reach.next()
            && matches!(
            && row.home % 4 != 1
            &["Prim".to_string()][..],
            &b""[..],
            &b"--@ antt-source-only 1\n--@ kernel k\n"[..],
            &format!("--@ reads complete 2 {}\n", reads.len()),
            &h3.reaches[..],
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (!self.is_a_place(src, s)).then(|| {
            ("all x".into(), "pub x".into())
            ("interface a", b"x"),
            ("source a", b"y"),
            ("source b", b"x"),
            (&[Some(EXP.to_string()), None], &[None, None]),
            (&h3.imports[0].tables, &h3.saw[0].tables),
            (&json!("module"), &Value::Null, &json!("s"))
            (&o["kernel_parts"], &o["written_by_this_build"]),
            (&o["kind"], &o["part"], &o["source"]),
            (&o["reads"], &o["sections"]["reads"]),
            (&self.axioms, "axioms", is_an_axiom),
            (&self.holes, "holes", is_of_the_holes_line),
            (&Value::Null, &json!(0))
            (&Value::Null, &json!(false))
            () => Limit::Bytes,
            () if made.bytes <= run.bytes && made.nodes > run.nodes => Limit::Arena,
            () if made.steps != run.steps => Limit::Steps,
            (all.iter().map(|(p, n)| Ok((*p, def_named(n)?)))).collect::<Result<Vec<_>, String>>()
            (at.start <= at.end).then_some(at)
            (covers.map(|it| json!({"text": it.spelling, "pub": it.public}))).collect();
            (d.assumed, d.signature) = (true, Signature::Admitted);
            (d.block.start, d.block.end),
            (globals, &mut *table),
            (h3.content.as_str(), again.content.as_str()),
            (Header::parse(&g).unwrap())
            (held.clone()).ok_or_else(|| NotWritten::ImportFromSource(module.clone()))
            (items, loading),
            (k, module, rank),
            (line.iter()).any(|it| it.0.as_array().is_none_or(|all| !all.is_empty()))
            (line.strip_prefix("--@ ")).map(|l| l.split_once(' ').unwrap_or((l, "")))
            (lines.iter())
            (named_read(true, "x"), named_read(false, "x")),
            (None, _) => Value::Null,
            (o["sort"], o["constructor"]) = (sort.into(), constructor.into());
            (o["view"], o["spelling"]) = (view.into(), spelling.into());
            (OWN, OWN),
            (r.block.start, r.block.end),
            (read(ReadKind::ConShared, "zero", h), true),
            (read(ReadKind::ModuleNamed, "l", h), false),
            (read(ReadKind::Named, "own x", h), true),
            (read(ReadKind::Named, "x", h), true),
            (read(ReadKind::NameTaken, "l.A.x", h), false),
            (read(ReadKind::Standing, "l.A.x l.A.y", h), false),
            (read(ReadKind::Standing, "l.A.x", h), true),
            (reads.iter()).all(|r| r.kind != ModuleNamed || named(r.name) == (r.hash == NAME_TAKEN))
            (reads.iter().find(|r| r.name.ends_with(".stale"))).map(|r| r.name.to_string())
            (sd.below, "below"),
            (sd.below_ty, "Below"),
            (sd.diag, "diag"),
            (sd.no_confusion, "NoConfusion"),
            (sd.no_confusion_fn, "no_confusion"),
            (sd.rec, "rec_below"),
            (sealed.interface_line, sealed.digest, sealed.body_start) = (None, None, head.len());
            (session.load_items(items, &format!("{module}."), &Pool::new(0), Schedule::Fifo))
            (shown.names.last_mut().expect("just seen or pushed")).entries_end =
            (Some(_), None) => return Err("damaged: the interface line is no JSON".into()),
            (Some(_), Some(interface)) => interface.clone(),
            (Some(r), Some(b)) => format!("--@ reads complete {} {}\n", r.len(), b.len()),
            (sum == Self::sum(&[&bytes]).as_bytes()).then_some(())?;
            (table.common.some_sets_wait).store(true, std::sync::atomic::Ordering::Relaxed);
            (two.0, of)
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )
            ))
            )));
            )));
            )),
            )),
            )),
            )),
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
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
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
            )?;
            )?;
            )?;
            )?;
            )?;
            + 12];
            ..Default::default()
            ..noted[1].clone()
            ..rd(ReadKind::Body, "M.x")
            ..row.clone()
            ..Spelled::default()
            ..Spelled::default()
            ..Spelled::default()
            ..Spelled::default()
            ..Spelled::default()
            ..Spelled::default()
            ..Spelled::default()
            .and_modify(|it| *it = false)
            .and_then(|it| it.hash_of(crate::records::ReadKind::Scope, &format!("{prefix}{name}")));
            .and_then(|so_far| so_far.checked_add(*directory));
            .and_then(|so_far| so_far.checked_add(reads_section.bytes()))
            .blocks
            .chain((24 << 10) - 400..(24 << 10) + 40);
            .chain((8 << 10) - 400..(8 << 10) + 40)
            .chain(self.datas(g).map(|d| ItemRef::Data(d.id)))
            .chain(self.records(g).map(|r| ItemRef::Record(r.id)))
            .chain(self.tactic_calls.iter().flatten().map(|it| it.at));
            .chain(self.unused.iter().copied())
            .chain(self.warnings.iter().map(|w| w.at()))
            .chain(t.modules.spelled(spelling))
            .chain(takes_something.then_some(&Default::default()))
            .checked_sub(1)
            .checked_sub(1)
            .collect()
            .collect()
            .collect(),
            .collect(),
            .collect(),
            .collect(),
            .collect(),
            .collect(),
            .collect(),
            .collect(),
            .collect();
            .collect();
            .collect::<Option<Vec<_>>>()
            .collect::<Result<_, String>>()?;
            .collect::<Result<_, String>>()?;
            .collect::<Result<Vec<_>, _>>()?;
            .collect::<Result<Vec<_>, _>>()?;
            .collect::<Result<Vec<_>, String>>()?;
            .collect::<Result<Vec<_>, String>>()?;
            .collect::<Result<Vec<_>, String>>()?;
            .collect::<Result<Vec<_>, String>>()?;
            .collect::<Result<Vec<_>, String>>()?;
            .collect::<Result<Vec<_>, String>>()?;
            .collect::<Result<Vec<_>, String>>()?;
            .collect::<Vec<_>>(),
            .contains(
            .contains("import lib.X not loaded from an artifact")
            .expect("a header")
            .expect("a header")
            .expect("a header")
            .expect("an object");
            .expect("an object");
            .expect("an object");
            .expect("the line")
            .filter(move |row| seen == Seen::Whole || row[2] != false)
            .filter(|d| !d.noted.is_empty())
            .filter(|m| !(first..table.len()).contains(&(m.0 as usize)))
            .filter(|m| home_of_row(table, *m, &wanted) == row.home)
            .filter(|m| table.common.shelf(*m).is_some() || table.filled(*m).is_some())
            .filter_map(|row| row[1].as_str())
            .flat_map(|d| std::iter::once(d.span).chain(d.noted.iter().map(|n| n.at)))
            .flat_map(|e| e.blocks())
            .flat_map(|part| part.as_object().expect("an object").clone())
            .get("con")
            .into_iter()
            .is_none()
            .is_none()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .json(&file)
            .json(&part)
            .json(&whole)
            .map(|(at, e)| {
            .map(|(at, text)| entry(ReadKind::Scope, text, at as u8))
            .map(|(b, l, p)| [b.module.0, *l, *p]))
            .map(|(c, all)| Ok((*c, helpers(all)?)))
            .map(|(c, n)| Ok((*c, def_named(n)?)))
            .map(|(d, report)| Ok(json!({"name": d.name, "kind": d.kind.name(), "span": place(d.span)?, "report": report})))
            .map(|(d, report)| {
            .map(|(it, place)| (it, (place, 0), mentions(it).unwrap_or_default()))
            .map(|(item, way)| match way {
            .map(|(name, way)| format!("--@ written {name} {}\n", how_it_is_written(way.as_ref())))
            .map(|calls| format!("--@ tactics {}\n", TacticCall::line(calls)))
            .map(|c| c.name.rsplit('.').next().unwrap_or(&c.name))
            .map(|d| NotedDecl::new(d.name.clone(), d.kind, d.span, d.noted.clone()))
            .map(|d| {
            .map(|d| {
            .map(|imp| NameRow::of(table, g, t, imp))
            .map(|it| (&**it.0, it.1))
            .map(|it| format!("--@ asked {}\n", it.words()))
            .map(|of| rows::at_the_blank(of).map_or(of, |it| it.0))
            .map(|passes| passes_said(t, passes_held(table, g, passes)))
            .map(|p| Ok(json!({"written": p.names, "span": place(p.at)?, "rooted": p.rooted})))
            .map(|reads| {
            .map(|read| OwnedRead { read, owner: None })
            .map(|row| &row.table.taken_at)
            .map(|row| (stated_name(&row.table).into_owned(), row.public)),
            .map(|row| format!("--@ stands {row}\n"))
            .map(|row| Vec::from_iter(row.iter().map(usize::to_string)).join(" "))
            .map(|row| {
            .map(|row| {
            .map(|shown| entry_json(shown, true))
            .map(|w| match w {
            .map(|w| {
            .map_err(|e| NotWritten::NotReadBack(e.to_string()))?;
            .map_err(|e| part_way(format!("interface: {e}")))?;
            .map_err(|why| format!("the skipped line: {why}"))
            .map_or(0, |before| self.names[before].entries_end);
            .map_or(0, |before| self.names[before].text_end);
            .map_or(bytes.len(), |i| pos + i + 1);
            .map_or(bytes.len(), |i| pos + i + 1);
            .module
            .ok_or("at-least")?,
            .ok_or("damaged: a stands line names a line that the file does not have")?;
            .ok_or_else(|| format!("derived definitions of `{sort}`: no constructor {c}"))
            .ok_or_else(|| format!("no definition {n} after loading"))
            .ok_or_else(|| {
            .or(home.map(|_| GlobalId(u32::MAX)))
            .or_insert(true);
            .position(|&b| b == b'\n')
            .position(|&b| b == b'\n')
            .position(|w| w == b"--@ head ")
            .then(|| item(row, &name))
            .then(|| self.header.interface_line.clone())?
            .then_some(crate::scope::HeaderWarning::Covered(covered))
            .transpose()?;
            .unwrap_err()
            .unwrap_err()
            .unwrap_or(crate::records::NAME_FREE)
            .windows(9)
            // (`after_a_refusal`: a checked file does not state it)
            // (a body that looks like a head line: the first such line is the one that counts)
            // (a head that parsed is of this build's format)
            // (a note of each kind there is; the words say nothing of the kind)
            // (a projection is a definition: a `def` row and a field's row could both name it)
            // (a source-only mark has no head line, and was parsed whole)
            // (all of the whole file's header but what stands after the head line)
            // (all of them where the first stood)
            // (also where the head's long lines were let go)
            // (asked when the item comes: `Table::settle`)
            // (by the name by which a file that passes the row on finds it again: it tells a constructor from a definition, and one module's row from another's)
            // (bytes are in the order of the texts that they spell, and a text stands before what it begins)
            // (each has a number of its own; that no two rows wait for one item is held where the numbers are given out)
            // (for the module itself and those below it: [`ModuleExports::sealed`])
            // (no `use` line looks at whether the KERNEL has a definition sealed. Who may unfold it is [`NameRow::sealed`])
            // (no longer than either: no list, in whatever order, makes this panic)
            // (not `Table::enter_row`: the scope checker may know the row under another name)
            // (re-made below)
            // (re-made below)
            // (read through [`Stated::interface`])
            // (the items themselves are not given: `antt print` lists them. By these two a reader sees whether two files hold the same)
            // (the last bytes of "items")
            // (what `printf ITEMS | sha256sum` says)
            // (what only a plug-in knows is asked of it in every run: `DepGraph::supplied`)
            // (what the view passes on, all together: the empty spelling)
            // a name declared ahead: its entry is there, read off the group's syntax, and must
            // a whole file that is cut down to its head is what the head read alone is, also once its interface has been parsed
            // be this row's (an install has asked [`fits_declared`] already)
            // the rest read after the head gives what the whole file gives, and a rest that is cut short is refused in the same words
            ["", "N", "a", "h"]
            ["begins", name] => AskedOutside::Begins(name.into(), true),
            ["begins-not", name] => AskedOutside::Begins(name.into(), false),
            ["below", whole, below] => AskedOutside::Below(whole.into(), Some(below.into())),
            ["below-nothing", whole] => AskedOutside::Below(whole.into(), None),
            ["covered", whole] => AskedOutside::Covered(whole.into(), true),
            ["given", name] => AskedOutside::Given(name.into(), true),
            ["means", path, meant] => AskedOutside::Means(path.into(), Some(meant.into())),
            ["means-nothing", path] => AskedOutside::Means(path.into(), None),
            ["mounted", child, library] => AskedOutside::Mounted(child.into(), library.into()),
            ["not-covered", whole] => AskedOutside::Covered(whole.into(), false),
            ["not-given", name] => AskedOutside::Given(name.into(), false),
            ["some-given"] => AskedOutside::SomeGiven,
            ["written", whole, path] => AskedOutside::Written(whole.into(), path.into()),
            [&self.key, &lengths, texts[0], texts[1]]
            [kind, at, spelling, module, names, through, rooted] => {
            [kind, at, spelling, module, names] => (kind, at, spelling, module, names, None),
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ];
            ]}],
            _ = crate::atomic_write::write_atomic(path, bytes);
            _ = path.parent().map(std::fs::create_dir_all);
            _ = std::fs::remove_file(path);
            _ => "--@ reads incomplete\n".to_string(),
            _ => Err(format!("no data declaration with sort {n} after loading")),
            _ => Err(format!("no record {n} after loading")),
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => return None,
            _ => return None,
            _ => {}
            _ => {}
            _ if axiom => {
            _ if row.instance => "instance".into(),
            _ if row.kind == GlobalKind::Bundle => "bundle".into(),
            _ if row.pattern && row.instance => "pattern and instance".into(),
            _ if row.pattern => "pattern".into(),
            ahead.len()
            ahead.len(),
            all.extend(on_the_line(line, called, is_one, src, self.handles.len())?);
            all.iter()
            antt_text::Item::Data(x) => Some((*x, session.data_sig(*x)?.clone())),
            ap,
            ap: sd.ap.iter().map(|(c, d)| (*c, def(*d))).collect(),
            asked,
            AskedOutside::Begins(name, did) => Some((name, *did)),
            AskedOutside::Begins(name, does) => {
            AskedOutside::Begins(name, false) => format!("begins-not {name}"),
            AskedOutside::Begins(name, true) => format!("begins {name}"),
            AskedOutside::Below(whole, below) => {
            AskedOutside::Below(whole, None) => format!("below-nothing {whole}"),
            AskedOutside::Below(whole, Some(below)) => format!("below {whole} {below}"),
            AskedOutside::Covered(whole, false) => format!("not-covered {whole}"),
            AskedOutside::Covered(whole, is) => {
            AskedOutside::Covered(whole, true) => format!("covered {whole}"),
            AskedOutside::Given(name, false) => format!("not-given {name}"),
            AskedOutside::Given(name, is) => json!({"kind": "given", "name": name, "answer": is}),
            AskedOutside::Given(name, true) => format!("given {name}"),
            AskedOutside::Means(path, meant) => {
            AskedOutside::Means(path, None) => format!("means-nothing {path}"),
            AskedOutside::Means(path, Some(meant)) => format!("means {path} {meant}"),
            AskedOutside::Mounted(child, it) => {
            AskedOutside::Mounted(child, library) => format!("mounted {child} {library}"),
            AskedOutside::SomeGiven => "some-given".into(),
            AskedOutside::SomeGiven => json!({"kind": "given", "name": null, "answer": true}),
            AskedOutside::Written(whole, path) => format!("written {whole} {path}"),
            AskedOutside::Written(whole, path) => {
            assert!(
            assert!(
            assert!(e.contains("bad notes line"), "{bad}: {e}");
            assert!(json_of(&mark.as_bytes()[..cut]).is_err(), "cut at {cut}");
            assert!(json_of(other.as_bytes()).is_err(), "{other}");
            assert!(seal(&file(other.0, other.1)) != seal(&first), "{other:?}");
            assert!(whole.interface().is_some(), "{padding}");
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(cut, head, "{padding}");
            assert_eq!(d.notes, spelled, "the strings are the notes, spelled");
            assert_eq!(entry_json(&entry, shown), Ok(expected), "{entry:?}");
            assert_eq!(format!("{joined:?}"), format!("{whole:?}"), "{padding}");
            assert_eq!(found, at.is_multiple_of(2), "{name}");
            assert_eq!(head, bytes[..end], "{padding}");
            assert_eq!(header.intact(&file), Ok(()));
            assert_eq!(header.json(&file), Err(says.to_string()));
            assert_eq!(kernel_parts(other), None, "{other}");
            assert_eq!(parsed.head().head_intact(&head), Ok(()), "{padding}");
            assert_eq!(place.is_some(), r.owner.is_some(), "{}", r.name);
            assert_eq!(read(whole[..cut].to_vec()), None, "{cut}");
            assert_eq!(read_head(&path).expect("read"), text);
            at(13, 14),
            at: Span { start, end },
            at_body = true;
            at_body = true;
            axioms,
            b"",
            b"--@ antt-checked x\n",
            b"--@ antt-records 12\n",
            b"--@ antt-source-only43\n",
            b"\n--@ antt-checked 42\n",
            b"no line at all",
            below.replace(d.unfold_rank) < below && d.unfold_rank >= m.numbering.first,
            below: named(4)?,
            below_ty: named(3)?,
            belows: named(6)?,
            beside("lib.T.AA"),
            beside("lib.U.AA"),
            beside_a_child,
            beside_a_child: exports.beside_a_child.contains(&imp.spelling),
            beside_a_child: false,
            beside_a_child: Vec::new(),
            block_in,
            block_in: 0,
            blocks: row.blocks.into_iter().map(block).collect(),
            body.len()
            body_start,
            bodyless,
            break;
            break;
            bytes,
            bytes.extend(Self::sum(&[bytes]).into_bytes());
            bytes: blob.len(),
            change(&mut changed);
            con: c.con,
            content,
            content_hash("w", &list),
            content_hash("w", &nothing),
            continue;
            continue;
            count: reads.len(),
            crate::incr::reuse::encode_reports(&[d], Default::default()).0
            crate::incr::reuse::encode_skipped(&[d.settled()], Default::default()).0
            crate::names::shown(&held)
            crate::names::shown(&row.name)
            crate::scope::HeaderWarning::Covered(c) => {
            crate::session::enter_given_tactics(text, self.file, table, scope_globals);
            crate::span::Placed::Ticket(k) => match handles.get(k as usize) {
            crate::span::Placed::Written | crate::span::Placed::Nowhere => {
            d, e.message
            d.depends_on_axioms = rests_on.map_err(|_| {
            d.errors = vec![
            d.mentions.clone(),
            d.mentions.clone(),
            d.name
            d.name
            d.signature = Signature::Admitted;
            data: data_key(g, c.data).into(),
            data: data_key(g, DataId(*d)).into(),
            data: data_key(g, s.data).into(),
            declarations,
            declarations: header.declarations,
            declared.kind, row.kind
            declared.site.span.end,
            declared.site.span.start,
            DeclKind::Data,
            def => Err(format!(
            denotes: "lib.M.D x".into(),
            denotes: "lib.M.x".into(),
            denotes: crate::incr::stable_name(table, g, imp.global).to_string(),
            diag: named(1)?,
            digest,
            directory,
            discrete: named(8)?,
            e.contains("\"f\"") && e.contains("([4,7], counted from byte 1"),
            e.limit.map(crate::elab::error::Limit::of),
            else {
            else {
            enter_tables(
            entry(ReadKind::Body, "M.a", 3),
            entry(ReadKind::Iface, "M.a", 2),
            entry(ReadKind::Iface, "M.ab", 5),
            entry(ReadKind::Named, "pub a", 6),
            entry(ReadKind::Scope, "M.a", 1),
            entry(ReadKind::Scope, "M.a.b", 4),
            entry(ReadKind::Standing, "M.a", 0),
            entry(ReadKind::Standing, "M.a.b", 1),
            Err("damaged: the header states more bytes than the file has".to_string())
            Err("unknown header key novel".to_string())
            Err((_, why)) => return Err(why),
            Err((hidden, why)) if from_outside => Err(hidden?.ok_or(why)?),
            Err((path, hidden)) => {
            Err(format!("the export `{spelling}` is of the {what} `{name}`"))
            Err(format!("{n} is not an item of module {module}"))
            Err(why) => {
            exe.len() >= 16 && exe.bytes().all(|b| b.is_ascii_hexdigit()),
            exports,
            f
            f.replace("--@ notes []\n", line).into_bytes()
            f[..6].copy_from_slice(b"\x7fELF\x02\x01");
            f[32..40].copy_from_slice(&64u64.to_le_bytes());
            f[54..56].copy_from_slice(&56u16.to_le_bytes());
            f[56..58].copy_from_slice(&(1 + segments.len() as u16).to_le_bytes());
            f[64..68].copy_from_slice(&1u32.to_le_bytes());
            false => (format!("{prefix}{path}"), module.len(), Vec::new()),
            false => all.entry(path).or_default().2.push(row),
            false => Err(format!(
            false => Header::parse(bytes),
            false => wrong(format!(
            file,
            file,
            file,
            file: FileId(0),
            first.copy_from_slice(&r.hash.0[..8]);
            fixity,
            fixity,
            fixity: "-".into(),
            fixity: (imp.fixity.as_ref()).map_or("-".to_string(), |f| fixity_json(f).to_string()),
            fixity: fixity.as_ref().map(fixity_row),
            fixity: fixity.map(fixity_of),
            fixity: row.fixity.map(fixity_of),
            fixity: row.fixity.map(fixity_of),
            for (_, waiting) in table.waiting_from(waiting_before) {
            for (at, text) in texts.iter().enumerate() {
            for (i, (align, notes)) in segments.iter().enumerate() {
            for (whole, seen) in views.filter(|it| it.1.is_some()) {
            for kind in kinds {
            for letter in ["a", "b", "é"] {
            for spelling in spellings(t).into_iter().chain(whole) {
            format!(
            format!(
            format!(
            format!("{mark}--@ module l.M\n"),
            format!("{mark}--@ why again\n"),
            format!("{mark}more\n"),
            format!("{text} {} {} {}", it.module, it.rest, it.gives)
            format!("{} {} {} {how}", p.names, p.at.start, p.at.end)
            g, table, scope, rows, &datas, exports, origin, &prefix, false,
            gl.name
            global,
            global,
            GlobalKind::Field { record, index, .. } => {
            globals,
            globals,
            Globals::on(antt_terms::StackBudget::UNLIMITED),
            h.asks_more(&without, &reaches, false)
            h.bytes(&[u8::from(*public)]);
            h.bytes(module.as_bytes());
            h.bytes(spelling.as_bytes());
            h.order_holds(&ranks(Some(2), Some(1))),
            h.parsed_reads(lying.as_bytes())
            h.reads
            h.str(beside.as_deref().unwrap_or_default());
            h.valid_for(
            h.valid_for(
            h.valid_for(&f, "sha256:00", all, false, |_| true, exp, stale)
            h.valid_for(&f, "sha256:00", all, false, |_| true, exp, stale)
            h.valid_for(&f, "sha256:00", all, false, |_| true, exp, stale)
            h.valid_for(&f, "sha256:00", all, false, |_| true, exp, stale),
            h.valid_for(&f, "sha256:00", all, false, |_| true, other_table, stale)
            h.valid_for(&f, "sha256:00", all, true, |_| true, exp, stale),
            h.valid_for(&f, "sha256:00", all, true, |_| true, other_table, stale)
            h.valid_for(&f, "sha256:01", all, false, |_| true, exp, stale)
            had: reads.then(whole).flatten().unwrap_or_default(),
            handles,
            has: (key.clone().into_bytes(), false),
            hash,
            hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()),
            hash: antt_text::hash::Digest([hash; 32]),
            hash: header.content.clone(),
            hash: one.hash(),
            hash: r.hash,
            head,
            header,
            header,
            header.json(&file[..file.len() - 1]),
            Header::parse(&file).map(|_| ()),
            Header::parse(&with(&format!("--@ notes {}\n", NotedDecl::line(&[d])))).unwrap()
            Header::parse(bad.as_bytes())
            Header::parse(tagged.as_bytes())
            held.len()
            hidden: crate::scope::LeftOut::new(hidden),
            hidden: crate::scope::LeftOut::new(hidden.iter().map(|h| h.to_string()).collect()),
            hidden: true,
            holes,
            identity: String::new(),
            identity: String::new(),
            if !line.is_empty() && !word.is_some_and(has_a_key) {
            if !matches!(view, "all" | "pub") {
            if !std::mem::replace(&mut stated, true) {
            if !waited_for.insert(n.to_string()) {
            if (index as usize) >= fields.len()
            if antt_text::digest::rank_read(place) != r.hash {
            if from < to {
            if held.insert(row.table.module.as_str()) {
            if its == key {
            if kinds != whole || *body_start != file.len() || !file.ends_with(b"\n") {
            if last.is_none_or(|last| shown.name(last) != entry.name.as_bytes()) {
            if let (Some(place), Some(owner)) = (place, r.owner) {
            if let Some(content) = line.strip_prefix("--@ content ") {
            if let Some(content) = line.strip_prefix("--@ content ") {
            if let Some(d) = d {
            if let Some(list) = rest[..end].strip_prefix(b"--@ holes ") {
            if let Some(u) = undo.as_deref_mut() {
            if mentions
            if placed.contains(it) {
            if r.hash != NAME_TAKEN && r.hash != NAME_FREE {
            if sealed && gl.kind != GlobalKind::Def {
            imports,
            imports_written,
            in_part: head.in_part(),
            index,
            index,
            index,
            index,
            index,
            index: Default::default(),
            interface: _,
            interface: InterfaceRead::of(header),
            interface_line,
            is_set: named(7)?,
            it.saw_modules = words.concat().into();
            ItemRef::Data(d.id),
            ItemRef::Def(d) => g.def(*d).filter(|d| d.body.is_assumed()),
            ItemRef::Def(id),
            ItemRef::Record(r.id),
            items,
            items: 0,
            items: crate::by_need::Directory::decode(header.directory_bytes(bytes))
            items: Object(it).items_named().map(str::to_string).collect(),
            json!("sha256:29880ed052f699700a5e91a7af3506ba233bd4f6bd20fe42625f94b49460c5ba")
            json!([{"steps": 1, "memory_bytes": 2, "memory_bytes_alone": false, "arena_nodes": 3}])
            json_of(mark.as_bytes()),
            k,
            kappa: row.kappa,
            kappa: sd.kappa.clone(),
            kernel,
            kernel_id(),
            kernel_parts("antt-checked-42/0.1.0/src-ab.unidentified-7-9"),
            KernelRef::Con(c) => (2, c.data.0, c.con),
            KernelRef::Con(c) => {
            KernelRef::Def(_) | KernelRef::Sealed(_) | KernelRef::Waiting(_) => "definition".into(),
            KernelRef::Def(d) if g.def(d).is_some_and(|x| x.body.is_assumed()) => {
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => (0, d.0, 0),
            KernelRef::Field(_) => "field".into(),
            KernelRef::Record(_) => "record".into(),
            KernelRef::Record(r) => (3, r.0, 0),
            KernelRef::Set => "ruleset".into(),
            KernelRef::Set if row.instance => "instances".into(),
            KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => return Ok(()),
            KernelRef::Sort(_) => "type".into(),
            KernelRef::Sort(s) => (1, s.data.0, s.sort),
            KernelRef::Tactic(_) => "tactic".into(),
            KernelRef::Unadmitted => {
            KernelRef::Waiting(_) => {}
            KernelRef::Waiting(_) if matches!(row.kind, GlobalKind::Field { .. }) => "field".into(),
            KernelRef::Waiting(_) if row.kind == GlobalKind::Record => "record".into(),
            KernelRef::Waiting(n) => (4, n, 0),
            key: key + added,
            kind,
            kind,
            kind,
            kind,
            kind: "definition".into(),
            kind: format!("{} {home}", NameRow::kind_of(table, g, imp.global)),
            kind: kind_row(&gl.kind, &local),
            kind: r.kind,
            kind: ReadKind::Named,
            kinds.extend(word);
            lacks: header.states_what_its_rows_lack(),
            lacks_rows: self.lacks_rows,
            let (_, at) = whole.head.clone().expect("a head line");
            let (cut, alone) = whole.cut_to_head(bytes.clone());
            let (interface, rest) = part(rest)?;
            let (items, rest) = part(rest)?;
            let (kind, id) = match item {
            let (line, rest) = modules.split_at(line_end(modules, 0));
            let (name, sealed) = waits_for(n).ok_or_else(|| absent("definition"))?;
            let (origin, none) = (Default::default(), &mut Default::default());
            let (sort, constructor) = r.name.split_once(' ').ok_or_else(damaged)?;
            let (ts, fields) = (
            let (view, spelling) = r.name.split_once(' ').ok_or_else(damaged)?;
            let (what, name) = (if a_field { "field" } else { "row" }, &gl.name);
            let [name, kind, at, notes] = v.as_array()?.as_slice() else {
            let again = || (header.interface().expect("seen in the first half")).into();
            let at = crate::span::Relative::of_json(v)?.at(Default::default())?;
            let at = from + (to - from) / 2;
            let at = |it: &&[std::sync::Arc<ModuleExports>; 2], path| it[0].block_path() == path;
            let bytes = sealed(&lines, b"\n--@ head nothing\nBODY");
            let con = (g.data(c.data).and_then(|x| x.cons.get(c.con as usize)))
            let d = NotedDecl {
            let def = (g.def(d)).filter(|x| x.body == antt_terms::globals::DefBody::Sealed);
            let denoted = denoted.ok_or_else(|| {
            let denoted = match rows::at_the_blank(&of) {
            let e = Header::parse(&with(bad)).unwrap_err();
            let earlier = |o| (index.get(&o).filter(|j| **j < i)).map(|_| table.get(o).clone());
            let end = at
            let end = rest.iter().position(|&b| b == b'\n').unwrap_or(rest.len());
            let exports = enter_tables(
            let f = String::from_utf8(file(None)).unwrap();
            let field = owner.and_then(|o| gl.name.strip_prefix(&*o.name)?.strip_prefix('.'));
            let file = file_with(more, b"");
            let file = sealed(
            let found = shown.hash_of(ReadKind::Scope, name).is_some();
            let free = Self::slots_for(self.name(at), slots.len()).find(|it| slots[*it] == 0)?;
            let globals: Vec<Value> = spans
            let has_a_key = |word: &[u8]| LINE_KEYS.iter().any(|(kind, _)| kind.as_bytes() == word);
            let head = head_of(file).expect("it reads");
            let head = read_head(&path).expect("read");
            let header = Header::parse(&file).expect("a header");
            let header = Header::parse(mark.as_bytes()).expect("a header");
            let heads = 64 + 56 * (1 + segments.len());
            let how = if p.rooted { "p" } else { "w" };
            let is_in = || match kind {
            let its = words.next()?;
            let joined = parsed.clone().with_the_rest(&bytes);
            let joined = thin.with_the_rest(&bytes).expect("it parses");
            let kind = crate::report::DeclKind::from_name(kind.as_str()?)?;
            let known = with_lower.min(with_upper).min(other.len());
            let last = shown.names.len().checked_sub(1);
            let line = (file.split(|&b| b == b'\n'))
            let lines = format!(
            let mark = format!(
            let mention = at(23, 24);
            let met = file.windows(kind.len() + 5).any(|w| {
            let mut bytes = std::fs::read(&path).ok()?;
            let mut changed = row.clone();
            let mut d =
            let mut d = DeclReport::new(name.to_string(), DeclKind::Definition, at(11, 12), status);
            let mut f = vec![0u8; heads];
            let mut first = [0; 8];
            let mut part = |of: &'b [u8]| of.split_at_checked(words.next()?.parse().ok()?);
            let mut places = slots.map_while(|it| (self.slots[it] as usize).checked_sub(1));
            let mut sealed = whole.clone();
            let mut session = antt_text::Session::on_globals(&mut *globals);
            let mut thin = parsed.clone();
            let mut words = std::str::from_utf8(line).ok()?.split_whitespace();
            let name = format!("{} {}", d.sorts[0].name, c.name);
            let name = name.as_str()?.to_string();
            let named = (list.iter()).filter(|r| r.kind == crate::records::ReadKind::Named);
            let noted = (notes.as_array()?.iter())
            let notes = [(b"GNU\0".as_slice(), 5, b"abc".as_slice()), build_id];
            let of = module_of_row(table, *it, name);
            let other = self.name(at);
            let own = |g| table.file_of(g) == denoted.file;
            let owner = row(record).filter(|o| o.kind == GlobalKind::Record);
            let parsed = HeadAlone::parse(&head).unwrap_or_else(|e| panic!("{padding}: {e}"));
            let piece = |from: u64, n: usize| Some(file.get(from as usize..)?.get(..n)?.to_vec());
            let place = u64::from_be_bytes(first);
            let ranks: Option<Vec<u64>> = row.iter().map(rank).collect();
            let reach = crate::scope::Reach::new(imports.iter().map(set).collect());
            let refused = entry_json(&entry, shown).expect_err("refused");
            let rejected = Status::Rejected;
            let rests_on = serde_json::from_value(entry[RESTS_ON_KEY].clone());
            let rows = passes.iter().filter(|row| row.gives.is_some() == gives);
            let rows = rows.filter_map(|it| {
            let rows::Module {
            let same = known + alike(&other[known..], &name[known..]);
            let set = |it: &&str| {
            let shared = crate::incr::con_shared_now(g, &d.sorts[0].name, &c.name);
            let shelved = crate::carried::shelf::Index::of(file, self).shown();
            let short = &bytes[..bytes.len() - 1];
            let sigs = session.items().iter().filter_map(|item| match item {
            let slots = Self::slots_for(name, self.slots.len());
            let Some((owner, KernelRef::Record(r))) = row(record)
            let Some(field) = field else {
            let Some(field) = gl.name.strip_prefix(&format!("{owner}.")) else {
            let Some(item) = (waits.then(|| table.by_need().definition(module, n))).flatten()
            let Some(line) = line else { continue };
            let sort = (g.data(s.data).and_then(|x| x.sorts.get(s.sort as usize)))
            let spelled: Vec<_> = d.noted.iter().map(Note::spelled).collect();
            let sum = bytes.split_off(bytes.len().checked_sub(Self::sum(&[]).len())?);
            let t = ModuleExports {
            let under = (path.clone() + ".").trim_start_matches('.').into();
            let views = [false, true].into_iter().zip(&line.tables);
            let waits = by_need && !is_in();
            let was = table.fields.insert(key, row);
            let whole = Header::parse(&bytes).unwrap_or_else(|e| panic!("{padding}: {e}"));
            let whole = ModuleExports::seen_whole_from(&set.module, &exports.module);
            let whole = t.block_path().map(|_| ALL_OF_A_BLOCK);
            let whole: [&[u8]; 4] = [b"antt-source-only", b"kernel", b"source", b"why"];
            let word =
            let words = Vec::from_iter(saw.iter().flat_map(|line| [&*line.module, " "]));
            level_names: row.levels,
            levels: sd.level_names.clone(),
            library,
            lines_gone: _,
            list.len()
            listed.push(module.into());
            loader.unwound(k, &*unwinding);
            made_under,
            mark.replace(
            mark.replace("--@ kernel k\n", ""),
            mark.replace("--@ why w\n", ""),
            match *it {
            match other.get(same).cmp(&name.get(same)) {
            match own.runs[kind].last_mut() {
            match row(sort).map(|o| (o.kind, o.kernel)) {
            match was {
            match was {
            match was {
            matches!(&h.reads, ReadsSection::Complete { count: 2, .. }),
            met.push((&**set, whole));
            module,
            module,
            module: module.into(),
            module: module.to_string(),
            module: Some(("lib.Other".into(), true)),
            module: text(module)?,
            modules = rest;
            modules.push(crate::scope::ModuleRow {
            modules: crate::scope::ModuleRows::new(modules),
            modules: ModuleRows::new(rows),
            move |m: &str| match m {
            name,
            name: &r.name,
            name: entry.name.clone(),
            name: name.into(),
            name: name.into(),
            name: named_read(false, "x").into(),
            name: scope_name,
            named(
            named(
            named(
            named(
            named("constructor", &con.name)?;
            named("definition", &name)?;
            named("record", &g.record(r).ok_or_else(|| absent("record"))?.name)?;
            named("record", &waits_for(n).ok_or_else(|| absent("record"))?.0)?;
            named("sort", &sort.name)?;
            named(*d, format!("tail_{}_{p}", con(*c)?))?;
            named.filter_map(|r| r.name.strip_prefix(&all)).any(&such)
            named: named.map(|it| it.map(def)),
            names,
            names,
            names.and_later(rows, &table.common.row_missed);
            names.and_those(crate::carried::shelf::Shown(shelf.clone(), under));
            names.iter().map(|n| format!("{prefix}{n}")).collect(),
            names: Default::default(),
            names: vec![row.clone()],
            namespace: exports.is_namespace(imp),
            namespace: false,
            namespaces,
            namespaces: Default::default(),
            natives,
            no_confusion: named(0)?,
            no_confusion_fn: named(2)?,
            None => all.entry(path).or_default().0.push(row),
            None => h.bytes(&[0]),
            None => kernel_build().to_string(),
            None => Ok(()),
            None => Ok(()),
            None => Ok(()),
            None => Ok(reads.len()),
            None => panic!("interface: a kind points outside the slice"),
            None => table.by_need().all_that_is_left(|module| module == self.k),
            None => Vec::new(),
            None => {
            not_had,
            noted
            noted,
            NotedDecl::line(&[inside])
            NotedDecl::new(
            NotedDecl::new(
            NotedDecl::new(
            notes,
            notes: header.notes.clone().unwrap_or_default(),
            notes: noted.iter().map(Note::spelled).collect(),
            nothing.len(),
            nothing.len(),
            NotWritten::RoundTrip(format!(
            NotWritten::RoundTrip(format!("cannot be encoded: {why}"))
            number,
            o["answer"] = (r.hash == NAME_TAKEN).into();
            o["hash"] = (r.hash != NAME_FREE).then(|| r.hash.to_hex()).into()
            o["items_sha256"],
            o["made_under"],
            o["place"] = place.into();
            object[key] = rows.collect();
            of == module || is_built_in(of) || imports(of)
            Ok(
            Ok(
            Ok(())
            Ok(1)
            Ok(2)
            Ok(exports)
            Ok(id) => (format!("src-{sources}.bid-{id}"), None),
            Ok(Loaded {
            Ok(row) => Err(row.spelling),
            Ok(row) => row,
            Ok(row) if row.public || !from_outside => Ok(row),
            Ok(table.waits(crate::elab::Waiting {
            one.clone(),
            one_each.take(&global)?;
            opened,
            opened,
            opened,
            opened,
            other => return Err(format!("unknown header key {other}")),
            out += &format!("--@ reaches {}\n", reaches.join(" "));
            out += line;
            out += line;
            out_of_turn(id).map_or((d.block.start, d.block.end), |at| (at, at)),
            over_parts,
            own(n)?;
            own: Default::default(),
            own: Default::default(),
            own_rows.insert(table.stable_name(g, row), row);
            owned(
            owned(read(ReadKind::Body, "l.A.x", h), Some("l.A")),
            owned(read(ReadKind::ModuleNamed, "l", NAME_TAKEN), None),
            owned(read(ReadKind::Scope, "l.M.x", h), None),
            owner: (name.starts_with("lib."))
            owner: None,
            owner: None,
            owner: owner.map(Into::into),
            parameter: p.0,
            part,
            passed_on: (rows.iter())
            passed_on: vec![("AA".into(), "lib.A".into(), true, Some(item.into()))],
            passed_on: vec![("N".into(), "lib.Other".into(), true, None)],
            passes,
            passes,
            passes: Default::default(),
            passes: passes_of(row.passes.as_deref(), &row_named)?,
            passes: passes_of(row.passes.as_deref(), &row_named)?,
            passes: passes_said(exports, passes_held(table, g, &imp.passes)),
            passes_on(&[("AA", "lib.A", false)]),
            passes_on(&[("AA", "lib.A", true), ("BB", "lib.B", true)]),
            passes_on(&[("AA", "lib.A", true)]),
            passes_on(&[("AA", "lib.B", true)]),
            passes_on(&[("BB", "lib.A", true)]),
            path: writes.then_some(path),
            paths,
            plain.then(|| NameRow::kind_of(table, g, row)),
            public,
            public,
            public,
            public,
            public,
            public: imp.public,
            public: row.public || !path.is_empty(),
            public: true,
            public: true,
            r.mentions.clone(),
            r.name
            rank,
            ranks.is_some_and(|ranks| ranks.windows(2).all(|w| w[0] < w[1]))
            rd(ReadKind::Body, "lib.X.fine"),
            rd(ReadKind::Body, "lib.X.fine"),
            rd(ReadKind::Body, "lib.X.foo"),
            rd(ReadKind::Body, "lib.X.foo"),
            rd(ReadKind::Body, "lib.Y.fine"),
            rd(ReadKind::Body, "lib.Y.stale"),
            rd(ReadKind::ConShared, "base.T base.c"),
            rd(ReadKind::Iface, "lib.X.foo"),
            rd(ReadKind::NameTaken, "free"),
            rd(ReadKind::NameTaken, "free.stale"),
            rd(ReadKind::Scope, "lib.X.baz"),
            rd(ReadKind::Scope, "lib.Y.bar"),
            reach: Default::default(),
            reach: Default::default(),
            reaches,
            read(file(&[(8, &[(b"GNU\0", 5, b"abc")]), (4, &[build_id])])).as_deref(),
            read,
            read: Read {
            ReadKind::Body,
            ReadKind::Iface,
            ReadKind::Named,
            ReadKind::Scope,
            ReadKind::Scope,
            ReadKind::Standing,
            reads
            reads.keep_the_owned();
            reads.len(),
            reads: reads_section,
            rec: named(5)?,
            record,
            record,
            record: gid(record)?,
            record: local(record),
            refused,
            Refused::NothingAdmitted(why)
            Refused::PartWay(why)
            rest = &rest[(end + 1).min(rest.len())..];
            rests_on,
            return Err("bad interface line".into());
            return Err("damaged: the header states more bytes than the file has".into());
            return Err("it was written anew since this run read its head".into());
            return Err("the source changed".into());
            return Err("this artifact does not list the module's reads".into());
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(no_file_of(&line.module));
            return Err(nothing("no interface line".into()));
            return Err(nothing(format!(
            return Err(NotWritten::RoundTrip(
            return Err(NotWritten::RoundTrip(
            return Err(NotWritten::RoundTrip(format!(
            return Err(NotWritten::Unadmitted(gl.name.clone()));
            return Err(NotWritten::Unadmitted(name.to_string()));
            return Err(why);
            return match self.lacks_rows {
            return None;
            return None;
            return None;
            return Ok(());
            return Ok(json!({
            return Ok(Vec::new());
            return places.find(|at| self.name(*at) == name);
            return self.row_spellings().chain(shelved).any(such);
            return ShownUnder(&[]);
            return Some("a read of it is of no module".into());
            return Some("it reaches other libraries".into());
            return Some("what it looked at is not known".into());
            return Some(id);
            return Some(id.iter().map(|b| format!("{b:02x}")).collect());
            rooted: through.as_ref().is_some_and(|(_, rooted)| *rooted),
            row.hash_into(&mut h);
            row.site.span.end
            row.site.span.start,
            row_answers(
            row_answers(g, prefix, gl, &entry.name, &earlier, &|_| None)
            rows.len()
            rows: it.into(),
            rows: Some(iface.rows),
            run.in_words()
            s.relative_to(Default::default())
            saw,
            saw_modules: _,
            scope_globals,
            scope_globals.mark_instance(row);
            scope_globals.mark_pattern(row);
            scoped_as = field;
            scoped_as = field;
            sd.below,
            sd.below_ty,
            sd.belows,
            sd.diag,
            sd.discrete,
            sd.is_set,
            sd.no_confusion,
            sd.no_confusion_fn,
            sd.rec,
            seal,
            sealed(&format!("--@ antt-checked {FORMAT}\n--@ {line}\n"), body)
            sealed,
            sealed.insert(global);
            sealed: Default::default(),
            sealed: exports.sealed.contains(&imp.global),
            sealed: false,
            seen,
            self.beside_a_child,
            self.is_a_place(src, s)
            self.namespace,
            self.public,
            self.sealed,
            self.unfold,
            serde_json::json!({ "globals": globals })
            shallow_exports_hash(&table, &globals, &t)
            show(ReadKind::ConShared, name.into(), shared);
            show(ReadKind::Iface, std::sync::Arc::clone(&s.name), hash);
            shown.entries.push((entry.kind.tag(), entry.hash));
            shown.hash_of(ReadKind::Body, "M.x"),
            shown_under(content, (&head, file.len() as u64), piece)
            shows,
            shows.len(),
            shows: shows.or_else(|| header.shown(bytes).ok().map(std::sync::Arc::new)),
            shows: shows_bytes,
            site,
            site: Some(site),
            skipped,
            slots[free] = u32::try_from(at + 1).ok()?;
            Some("abcd01")
            Some((k, bytes)) => late.entry(path).or_default().push(crate::scope::Unseen {
            Some((module, public)) => {
            Some((name, _)) => Err(format!(
            Some((name, _)) => Err(format!(
            Some(42)
            Some(_) => table.by_need().at_opening(self.k, self.in_part),
            Some(antt_text::hash::Digest([7; 32]))
            Some(bid) => format!("src-{SOURCE_STAMP}.bid-{bid}"),
            Some(bytes.strip_prefix(key.as_bytes())?.to_vec())
            Some(cell) => {
            Some(DataName::Record(r)) => Ok(r),
            Some(DataName::Sort(s)) => Ok(s.data),
            Some(def) if *def.name == format!("{sort}.{suffix}") => Ok(()),
            Some(i) => *i,
            Some(json!({"format": 42, "version": "0.1.0", "src": "ab", "bid": null}))
            Some(line) => {
            Some(NotedDecl::new(name, kind, span(at)?, noted))
            Some(o) => Err(format!(
            Some(which) => Err(format!(
            sort: s.sort,
            sort: sd.sort.sort,
            sort: SortRef { data, sort },
            source,
            source_only,
            SOURCE_STAMP_CRATES,
            span,
            span: Span { start: 8, end: 10 },
            Spelled {
            Spelled {
            Spelled {
            Spelled {
            Spelled {
            Spelled {
            Spelled {
            Spelled {
            Spelled::default(),
            spelling,
            spelling,
            spelling: text(spelling)?,
            spelling: Unmarked::of("N"),
            spellings(&t).into_iter().collect::<Vec<_>>(),
            stands,
            StandsFor::Con { data, con } => KernelRef::Con(ConRef {
            StandsFor::Def(n) => definition(table, n, false)?,
            StandsFor::Field(n) => KernelRef::Field(def_named(n)?),
            StandsFor::Field(n) if matches!(kind, GlobalKind::Field { .. }) => {
            StandsFor::Record(n) => KernelRef::Record(record_named(n)?),
            StandsFor::Record(n) if kind == GlobalKind::Record => definition(table, n, false)?,
            StandsFor::Sealed(n) => definition(table, n, true)?,
            StandsFor::Set => KernelRef::Set,
            StandsFor::Sort { data, sort } => KernelRef::Sort(SortRef {
            StandsFor::Unadmitted => KernelRef::Unadmitted,
            stated,
            stated.join("; or "),
            stated.len(),
            stated_format(b"--@ antt-checked 42\n--@ kernel k\n"),
            stated_spelling(e, m.spelling.characters()).into_owned(),
            std::fs::write(&path, &bytes).expect("written");
            std::fs::write(&path, text).expect("written");
            std::panic::resume_unwind(unwinding)
            String::from_utf8_lossy(&line[key.len()..]).into_owned()
            summands: summands.iter().map(|(q, n)| (q.0, *n)).collect(),
            syntax: Vec::new(),
            syntax: Vec::new(),
            table,
            table.by_need_mut().note_that_it_rests_on_nothing(k);
            table.came(came);
            table.data_sigs.extend(sigs);
            table.its_hash_is(row, hash);
            table.rhash(g, row),
            table.stable_name(g, row),
            table.stable_name(g, row),
            table: std::sync::Arc::new(view("lib.Other", Vec::new(), &[])),
            Table::default(),
            table_of,
            tables,
            tactic_calls,
            tails,
            tails: sd.tails.iter().map(|(c, all)| (*c, helpers(all))).collect(),
            taken_at: Default::default(),
            taken_at: Default::default(),
            takes,
            takes,
            takes: Default::default(),
            takes: vec![String::new()],
            takes: vec![String::new()],
            text.find("--@ head ").expect("a head line"),
            text.find("--@ interface ").expect("an interface line"),
            text.find("--@ items ").expect("an items line") < head_at && head_at < interface_at
            thin.its_turn_is_over();
            through: through.map(|(module, _)| module),
            true => (module.to_string(), 0, iface.beside_a_child.clone()?),
            true => (self.0).parsed_on(Some(FORMAT.to_string()), bytes, len, (false, true)),
            true => all.entry(path).or_default().3.push(spelling),
            true => Ok(()),
            true => Ok(()),
            u.derived.push(((data.0, sort), was));
            u.derived_for.extend(told);
            u32_at(ph, 0)?,
            u64_at(ph, 32)?,
            u64_at(ph, 48)?,
            u64_at(ph, 8)?,
            unfold: !row.shut,
            unfold: imp.unfold,
            unfold: row.unfoldable,
            unfold: true,
            unowned,
            unreachable!("a module writes its own rows, and none of them waits")
            unused,
            vec![
            walked,
            warnings,
            was_used: false,
            whole: false,
            whole: true,
            why,
            with(&|r| r.beside_a_child = true),
            with(&|r| r.denotes = "lib.N.x".into()),
            with(&|r| r.fixity = "{}".into()),
            with(&|r| r.kind = "constructor of lib.M.F".into()),
            with(&|r| r.kind = "constructor of lib.M.T".into()),
            with(&|r| r.namespace = true),
            with(&|r| r.passes = "takes 1 passes 0".into()),
            with(&|r| r.public = false),
            with(&|r| r.sealed = true),
            with(&|r| r.unfold = false),
            with_tactics: None,
            without_a_body("a", Status::Axiom),
            without_a_body("h", Status::HasHoles),
            written,
            {
            {
            |d: &str| (self.hash_of(crate::records::ReadKind::Standing, d)).map(|place| place.0);
            |line: &Option<crate::records::ReportJson>, called: &str, is_one: Is| {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = row;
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
            }))
            }));
            }),
            }),
            }),
            }),
            });
            });
            });
            });
            })?;
            })?;
            })?;
            },
            },
            },
            },
            },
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
        != Some(interface_line.as_bytes())
        !self.0.at_its_turn().written.is_empty()
        !self.0.unowned && self.0.reads != ReadsSection::Incomplete
        "--@ antt-checked {FORMAT}\n--@ kernel {kernel}\n--@ module {name}\n--@ library {library}\n--@ source {source}\n--@ content {content}\n"
        "antt-checked-{FORMAT}/{}/{}",
        "asked" => (m.asked.iter())
        "axioms",
        "bid": rest.strip_prefix("bid-"),
        "format": format.parse::<u32>().ok()?,
        "holes",
        "its executable has no build id that antt can read, which is the one a linker writes into a 64-bit little-endian ELF file. antt's cargo build asks for one on Linux (crates/antt/build.rs); under another build system, pass -Wl,--build-id to the compiler driver that links".to_string()
        "lifted" => DeclKind::Lifted,
        "not-had" if !m.not_had.is_empty() => format!("--@ not-had {}\n", m.not_had.join(" ")),
        "notes" => notes_line(&m.notes),
        "paths" => format!("--@ paths {}\n", paths.join(" ")),
        "reaches" => format!("--@ reaches {}\n", m.reaches.join(" ")),
        "record" => DeclKind::Record,
        "saw" => saw.iter().map(|it| it.line(key)).collect(),
        "set" => DeclKind::Set,
        "sort" => DeclKind::Data,
        "src": src,
        "stands" => (stands.iter())
        "tactics" => (m.tactic_calls.iter())
        "there is a hash of every item that the kernel holds",
        "unowned" if m.unowned || m.reads.is_none() => "--@ unowned\n".into(),
        "version": version,
        "warnings" => format!("--@ warnings {}\n", json!(warnings)),
        "written" => (m.written.iter())
        #[cfg(test)]
        && !listed(&head.0.axioms)
        && (!walks || head.handles().is_empty())
        && (!walks || said[3].is_empty())
        && head.0.skipped.is_none()
        && head.rests_on().is_empty()
        && head.tactic_calls().is_none();
        && head.unused().is_empty()
        && head.warnings().is_empty()
        && none(&said[2])
        && none(&said[4])
        && none(&said[5])
        && none(&said[6])
        && none(&said[7])
        && resting.is_empty();
        && said[1].trim().is_empty()
        && said[9].is_empty()
        &'g self,
        &'g self,
        &'g self,
        &(shows.iter().cloned())
        &crate::records::ReportJson(listed),
        &datas,
        &format!("{}.", m.name),
        &globals,
        &listed,
        &mut Default::default(),
        &mut self,
        &mut self,
        &mut self.stated
        &rows,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.0.at_its_turn().asked
        &self.0.at_its_turn().imports
        &self.0.at_its_turn().not_had
        &self.0.at_its_turn().paths
        &self.0.at_its_turn().reaches
        &self.0.at_its_turn().saw
        &self.0.at_its_turn().walked
        &self.0.content
        &self.0.handles
        &self.0.kernel
        &self.0.library
        &self.0.made_under
        &self.0.module
        &self.0.passes
        &self.0.refused
        &self.0.seal
        &self.0.source
        &self.0.tables
        &self.0.unused
        &self.0.warnings
        &self.0.why
        &self.stated
        &self.text[from..self.names[at].text_end]
        (
        (!bodyless.is_empty()).then_some(&bodyless[..]),
        ((p as usize) < row.levels.len()).then_some((LevelParam(p), least))
        (0, 0) if text.is_empty() => text,
        (_, GlobalKind::Con { sort: of } | GlobalKind::Field { record: of, .. }, Some(two)) => {
        (BlockId { file, module }, levels, parameters)
        (bytes, HeadAlone(self))
        (came.filter(|_| !row.axiom)).ok_or_else(|| format!("no {whole} after loading"))?;
        (decl.cons.get(c as usize))
        (from..slots).chain(0..from).take(64)
        (g, table, scope): (&Globals, &Table, &GlobalTable),
        (GlobalKind::Con { sort }, KernelRef::Con(c)) => {
        (GlobalKind::Def | GlobalKind::Lifted | GlobalKind::Bundle, KernelRef::Def(d)) => {
        (GlobalKind::Def | GlobalKind::Lifted | GlobalKind::Bundle, KernelRef::Waiting(n)) => {
        (GlobalKind::Def, KernelRef::Sealed(d)) => {
        (GlobalKind::Def, StandsFor::Def(it) | StandsFor::Sealed(it))
        (GlobalKind::Field { record, .. }, KernelRef::Waiting(n)) => {
        (GlobalKind::Field { record, index, .. }, KernelRef::Field(d)) => {
        (GlobalKind::Record, _) => None,
        (GlobalKind::Record, KernelRef::Record(r)) => {
        (GlobalKind::Record, KernelRef::Waiting(n)) => {
        (GlobalKind::Record, Some(DataName::Record(r))) => Some(KernelRef::Record(r)),
        (GlobalKind::Set, KernelRef::Set) => {}
        (GlobalKind::Sort, KernelRef::Sort(s)) => {
        (globals, table),
        (globals, table): (&Globals, &mut Table),
        (globals, table, scope): (&mut Globals, &mut Table, &mut GlobalTable),
        (iface.get("globals").and_then(Value::as_array)).ok_or("it has no `globals` list")?;
        (index.get(name)).filter(|it| lines.is_none_or(|imports| may(it, imports)))
        (it.interface_line, it.digest, it.body_start) = (None, None, end);
        (it.not_had, it.asked) = Default::default();
        (it.stands, it.paths, it.stated.walked) = Default::default();
        (it.stated.imports, it.stated.imports_written, it.reaches) = Default::default();
        (items.into_iter().zip(0..))
        (k, &late.name, late.rank, FileId(k as u32 + 1), late.seen),
        (k, module, rank, file, seen): (usize, &str, u64, FileId, Seen),
        (KernelRef::Con(_), _, Some((_, con))) => (con, g),
        (list.as_ref()).is_some_and(|list| list.0.as_array().is_some_and(|list| !list.is_empty()))
        (loader, loading),
        (loader, loading): (&mut crate::by_need::Loader, crate::session::Loading),
        (loader.open(
        (module, texts, file): (&str, [&str; 2], FileId),
        (n > 0 && !allow_holes).then(|| {
        (None, false) => Ok(()),
        (None, None) => {}
        (None, None, false, None),
        (path.into(), e.takes, hidden.map(str::to_string).collect())
        (rest, header): (TakenApart, std::borrow::Cow<'h, Header>),
        (rest, std::borrow::Cow::Owned(header)),
        (rows, own, exports): (&[GlobalId], &Own, &ModuleExports),
        (rows.into_iter().flatten())
        (self.0.directory.saturating_add(self.0.shows)).saturating_add(self.0.reads.bytes())
        (self.0.holes.as_ref()).is_some_and(crate::incr::reuse::counts_goals)
        (self.2 == *head).then_some((self.0, self.1))
        (self.at_its_turn().asked.iter()).filter_map(|it| match it {
        (self.defs(g).map(|(id, _)| ItemRef::Def(id)))
        (self.ends_at(), seal_of(kept).unwrap_or(kept).into())
        (self.has.0).extend([line.as_bytes(), interface.as_bytes(), &body].concat());
        (self.hash_of(crate::records::ReadKind::Named, &view)).is_some()
        (self.interface.iter()).flat_map(move |it| modules_denoted(&it.rows, seen))
        (self.shows.clone()).filter(|_| loader.sets_wait && !self.in_part)
        (self.src.as_ref()).map_or(Ok(()), |src| header.sites_fit(src))?;
        (self.stands.iter()).all(|row| {
        (site.at(origin)).ok_or_else(|| format!("a span out of range: {}", site.json()))
        (Some(d), Some(_)) => named(d, "set_by_fields".to_string())?,
        (Some(d), true) => named(d, antt_text::names::Made::Belows.to_string()),
        (Some(reads), Some(blob)) => ReadsSection::Complete {
        (start <= end && !covered.names.is_empty())
        (t, at) = (next, at + 1);
        (takes, 0) => format!("takes {takes} passes {text}"),
        (takes, _) => format!("takes {takes} and terms, passes {text}"),
        (v.as_array().ok_or("bad notes line: not a list")?.iter())
        (written.filter_map(|(name, way)| Some((name.clone(), way.clone()?)))).collect()
        )
        )
        )
        )
        )
        ))
        ))
        ))
        ))
        ))
        ))
        )))
        )));
        )));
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
        )]);
        *damaged.last_mut().expect("bytes") ^= 1;
        ..half
        ..loaded
        ..Stated::default()
        .0
        .and_then(|it| it.strip_suffix('.'))
        .as_array_mut()
        .chain(&m.saw)
        .chain(&rows.lines_named)
        .chain((!t.modules.is_empty()).then_some(""))
        .chain((t.takes_in_all() != (0, 0)).then_some(WHAT_IT_TAKES))
        .chain(t.hidden.iter())
        .chain(t.modules.iter().map(|row| row.spelling.characters()))
        .collect()
        .collect()
        .collect(),
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect::<Result<_, _>>()?;
        .count()
        .expect("reports are encoded as a list");
        .exports
        .filter(looked_up);
        .filter(move |(row, _)| seen == Seen::Whole || row.public)
        .filter(|it| !sets_wait_in.is_some_and(|module| is_for_later(it, module)))
        .filter(|it| line(*it) == KernelRef::Unadmitted);
        .filter(|row| !matches!(table.get(*row).kernel, KernelRef::Tactic(_)))
        .filter_map(|(row, waits)| row.as_ref().ok().filter(|_| !waits))
        .filter_map(|it| match it {
        .filter_map(|name| table.by_need().late_owner(name))
        .flat_map(move |it| -> Box<dyn Iterator<Item = &'g str> + 'g> {
        .flat_map(|(e, seen)| e.names.iter().map(move |i| (e, seen, i)))
        .flatten()
        .flatten()
        .flatten()
        .flatten()
        .imports
        .into_bytes();
        .iter()
        .iter()
        .iter()
        .iter()
        .map(|(module, _)| module.as_str())
        .map(|(row, _)| rows::at_the_blank(&row.of).map_or(&*row.of, |it| it.0))
        .map(|(written, module, _)| (written, module))
        .map(|d| d.name.to_string())
        .map(|d| format!("{own_prefix}{}", d.name))
        .map(|it| &it.0.spelling);
        .map(|it| &it.name);
        .map(|it| &it.spelling);
        .map(|p| {
        .map(|row| json!({"spelling": dotted(&row[0]), "name": dotted(&row[1]), "pub": row[2], "module": true}));
        .map(|row| row.iter().map(place).collect())
        .map(|w| match w {
        .map_err(nothing)?;
        .map_err(NotWritten::NotReadBack)?;
        .map_err(NotWritten::NotReadBack)?;
        .map_err(|e| format!("a body was refused by the kernel: {:?}", e.kind))
        .map_err(|e| NotWritten::NotReadBack(format!("its header does not parse: {e}")))?;
        .map_err(|why| format!("the skipped line: {why}"))
        .map_err(|why| format!("the {called} line: {why}"))?;
        .modules
        .name;
        .numbering(crate::session::numbered(rank));
        .ok_or("derived definitions are given for a data declaration the kernel does not hold")?;
        .ok_or_else(|| {
        .partition(|it| index.contains_key(&it.2.global));
        .rows()
        .skipped_rows(m.src)
        .take_while(|(a, b)| a == b)
        .taking_bodyless(bodyless(&prefix, holed))
        .to_string()
        .unwrap();
        .unwrap_or_default()
        .without_bodies(m.src)
        .zip(0..))
        // (`--@ stands 1 0`: lib.Y, whose line is the second, below lib.X)
        // (`gid` gives ids of this slice only; a row not yet entered is not there to be found. A row that stands for nothing in the kernel has nothing to answer for, as where it is
        // (`null`: the view said nothing of the spelling; the item rests on no axiom)
        // (`∀` stands at bytes 4..7 of this text)
        // (a declaration that was plainly skipped: it mentions `r`, which was refused)
        // (a definition the kernel holds with no body stands in by its signature: `Table::assumed`. Its row says whether it is an axiom:
        // (a graph holds thousands of heads)
        // (a mark's lengths are held to no body where the header is read, and may be any number)
        // (a note segment is tens of bytes; one past this size is not read)
        // (a part has no read that goes by what its module reaches)
        // (a part is of no text)
        // (a part is of no text, and does not state its module's table: `crate::carried`)
        // (A row that waits goes by the hash that the file shows for it. A load of the whole file asks nothing of that list, and a file in which the list alone is damaged is
        // (A set has no kernel name, nor has a row that stands for nothing in the kernel: the stable name of either is made from this. Any other `kernel` is an
        // (a set stands for nothing in the kernel: whatever it lists, what a form makes of it the kernel checks)
        // (and bytes that are too few for what the header states, which would be cut out of bounds)
        // (and it can be had by the head and the list alone)
        // (by itself: the macro's depth of recursion goes by the number of keys)
        // (by themselves, for the macro's depth; and not "refused": by that key `antt print --json` tells the line of a file that it could not read)
        // (cut in the head line itself: all that is there is given, and it is refused as a head)
        // (from the module's beginning, before which nothing lies)
        // (hashed with the row that denotes the module)
        // (Held in every build: were a kind of line to come without its row in the table, the object would leave out something that the file states, and nobody
        // (in a group they settle with it)
        // (in the order of (name, kind), as [`shows`] gives a list)
        // (in three parts: one literal of this size is more than the macro takes)
        // (it follows from the name)
        // (its own axioms and holes have lines of their own)
        // (never written: [`interface`] leaves a tactic's row out, and [`stands_for`] refuses one)
        // (not apart, every read is asked)
        // (of a block to which no `pub` row leads, not all was looked up)
        // (of a file whose items are held to what its own step states, such a read is that step's to answer for)
        // (one line, whatever a message holds)
        // (only which of two places is the greater is ever asked: [`Shown::stand`])
        // (or later, if the file shows the set's hash)
        // (put together by [`named_read`])
        // (SHA-256 of the bytes and of nothing else, as any tool makes it. [`sha256`], by which the file's own hashes are made, puts the length before them.)
        // (the byte named: the first of the span's two offsets that is no boundary of the
        // (the definition's place among its module's: [`shows`])
        // (the empty source has the one position 0)
        // (The item has not entered: it is held by the name under which it will be looked for, and a lifted definition is never sealed. That the
        // (the kernel items are in; the tables may hold a prefix of the module's globals)
        // (the list to look things up in is made of the list as it is handed out)
        // (the read holds while the definitions stand in this order: there is nothing more to it)
        // (the second pair is out of order; a definition that has no place)
        // (these stay, for [`Head::written_otherwise`]: few files have one)
        // (these three are held row by row: [`NameRow::of`])
        // (these two: [`hash_supplied`])
        // (under the empty spelling, all that it passes on)
        // (under the empty spelling: the rows that denote modules, all together)
        // (what a module shows no entry for, its table says nothing of)
        // (what a plug-in's module imports is under the table's hash, and their order is not)
        // (what follows cuts `file` by the lengths that the header states)
        // (what it passes on, all together: [`Spelled::passed_on`])
        // (What unwinds out of the entering of the rows is told as what unwinds out of a load of items is: `Loader::enter`.)
        // (when the rows have been followed to their end, the next of the sets that are reached, and then its rows)
        // (written sorted by name: "base.T base.c" before "lib.X.foo")
        // [`NotedDecl::parse_line`], and should one come here its start is named)
        // `free.stale`, which would fail, has no owner: no other module's edit moves it, and it is not asked
        // `Table::axioms`. A row of anything else that says so is refused.)
        // a byte of the head: neither stands
        // a byte of the interface line: the head stands, the file does not
        // a byte of the items
        // a byte of the list: the digest line does not see it, and whoever reads the list does
        // a field's entry is also indexed by (kernel record, field index): where `r.f` and a
        // a file found valid where its module reaches other libraries is re-written with that line brought up to
        // a file header, a load segment's program header, then a note segment (its alignment and
        // a global of THIS slice by its local index (kinds only point within a declaration
        // a hash is always stored beside the module's name
        // A mark has no checksum. It is written whole, as four lines and nothing more (`crate::session`, `marker_text`), so one that was cut short, or that holds
        // a number of this run, only compared with others of the same run
        // a read of a module that was only looked at is asked like an import's
        // a reads line claiming more bytes than the body has; one with a word too many
        // A search by halves. The names are long and begin alike, with their module's name. What `name` has in common with the nearest name found to stand
        // a set's members: each is a row entered before this one, of this module or of one loaded before it, found
        // admitted reference.)
        // after a note padded to 4, in a segment that says 8
        // after another note, whose three bytes are padded to 4 or to 8 by the segment's alignment
        // another number of reads than is stated; a report on the line where it does not belong
        // another vendor's note of that type, an empty id, no note, no note segment
        // anything else, is told by that. A byte that was changed inside a line is not seen.
        // before it, and with the nearest found to stand after it, it has in common with every name between those two: that much is not compared again.
        // both are keyed by the same constructors (`Y.ap_c`, `Y.tail_c_d`)
        // by its stable name: in the session's index, or, a row of this very slice, in `own_rows`
        // date ([`refreshed`]): the notes line goes along as it was, under the new digest
        // each view's hash is kept in a place of its own (`Header::tables`, `SeenLine::tables`); two views can hash alike
        // every row of the table but a part's and a mark's own has been met
        // file has it, so that nothing of the line is left out. (That is in the writing build's own form: [`FORMAT`].)
        // file. A run with less stack can still take a file that it could not have made: a known fault
        // group, so never outside a module or a group)
        // How much stack is left depends on the thread. Code that lets an admitted result depend on it calls `Recorder::limit_felt`, and the module gets no
        // in a second note segment, after one that has other notes only
        // in the elaborator's table)
        // incomplete
        // item is sealed or not as the row says is held when it comes: `Table::settle`.)
        // its notes) for each of `segments`
        // kept. So of such a file every item enters now, and no row waits.)
        // lengths that run past the segment, a cut file, another kind of file
        // many names that begin alike: every third text of up to five letters is listed, and each is asked for
        // more than a head is no head; a file with no head line is given whole, as a source-only mark is, and an empty one
        // names that all want one slot
        // no line that is judged by stands behind the head line, and no interface line before it
        // no reader can go through it, and a scope check that asks of one spelling gets a read of that spelling ([`crate::scope::LeftOut`])
        // NOT STATED. Each arena that `antt` itself opens gets these two from its nodes (`ArenaCapacity::with_nodes`), so more nodes is never less of either. A host
        // Notes are padded to their segment's alignment. But the linker mold puts notes that are padded to 4 into a
        // past the end; an end before its start; a sum and a number past 32 bits
        // record literal find the field's implicit skeleton (`Table::fields`)
        // refused: another shape; a kind that is none; an end before its start; a note without its kind, as format 42 had it, or of no kind that there is; two lines; none
        // segment that is aligned to 8, so such a segment is read both ways.
        // source; a span that ends before it begins is refused where the line is parsed,
        // that sizes them by hand is not held to that: a file made with more room in them can serve its run
        // The declarations that the body holds with no body, as the two lines report them: what a reader of any build can go by, and beside it each report as the
        // the header line announcing more reads than the blob holds
        // the offsets against a source: "data T ∀x" is 11 bytes, ∀ at 7..10
        // the row of a definition, a record or a field: it stands for the item if that is in, and else waits for it
        // the same sites one byte on: 5 is inside `∀`
        // the scope checker's entry can name it differently (a field: `fst` there, `Pair.fst`
        // the tables are asked apart too
        // what is malformed is named: a blob that is cut short, and one with a byte too many
        // where the writer did not have all the reads there is no list, which is not an empty one
        // Whether it can be: every module that it looked at has a file in this run
        // would see it. No test can draw this today: a line that [`Header::parse`] does not know is refused there.)
        // written.)
        [
        [
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ]));
        ]));
        ]);
        ]);
        ]);
        ],
        ],
        ];
        ];
        ];
        ];
        ];
        ];
        ];
        ];
        _ => (name, g),
        _ => 0,
        _ => DeclKind::Definition,
        _ => Err(format!(
        _ => g.lookup(&whole).map(KernelRef::Field),
        _ => None,
        _ => None,
        _ => ReadsSection::Incomplete,
        _ => return wrong("is of one kind and the kernel item it stands for of another".into()),
        _ => String::new(),
        _ => {
        all.sort_by_key(|d| d.span.start);
        antt_text::binary::NotEncodable::NoSignature(n) => NotWritten::RoundTrip(format!(
        antt_text::binary::NotEncodable::Term(why) => {
        antt_text::binary::read_back(&body, g, &items, &data_sig, &prefix).ok()?;
        antt_text::binary::read_back_with(m.lists, &body, source, &items, &data_sig, &own_prefix)
        antt_text::Item::Data(x) => ItemRef::Data(x),
        antt_text::Item::Def(d) => ItemRef::Def(d),
        antt_text::Item::Record(r) => ItemRef::Record(r),
        apart: bool,
        apart: bool,
        arena,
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
        assert!(!h.order_holds(&ranks(Some(3), Some(9))), "the other order");
        assert!(!shown.slots.is_empty());
        assert!(!shown.stand("M.a M.a.b M.a") && !shown.stand("M.a M.ab"));
        assert!(alone("sha256:another", &bytes).is_none());
        assert!(alone(&h.content, &bytes[..bytes.len() - 1]).is_none());
        assert!(at(0, 0).notes_fit("").is_ok());
        assert!(at(0, 1).notes_fit("").unwrap_err().contains("at byte 1"));
        assert!(e.contains("no notes line"), "{e}");
        assert!(e.contains("two notes lines"), "{e}");
        assert!(h.asks_more(&all, &reaches[..1], false).is_some());
        assert!(h.head_intact(&before).is_err() && h.intact(&before).is_err());
        assert!(h.head_intact(&behind).is_ok() && h.intact(&behind).is_err());
        assert!(h.intact(&damaged).is_err() && h.parsed_shows(&damaged).is_ok());
        assert!(h.intact(&damaged).is_ok() && h.parsed_shows(&damaged).is_err());
        assert!(h.interface().is_some_and(|i| i.get("globals").is_some()));
        assert!(h.items_body(&f).is_empty(), "no items in this file");
        assert!(h.notes_fit("data T").unwrap_err().contains("at byte 10"));
        assert!(h.notes_fit(src).is_ok(), "{:?}", h.notes_fit(src));
        assert!(h.order_holds(&ranks(Some(9), Some(3))));
        assert!(h.parsed_reads(&f).expect("ok").is_none());
        assert!(h.shown(&damaged).is_err() && alone(&h.content, &damaged).is_none());
        assert!(h2.notes_fit(src).unwrap_err().contains("at byte 8"));
        assert!(h3.intact(&again.bytes).is_ok());
        assert!(header.part.is_none(), "a part is opened by its clusters");
        assert!(kernel_id().ends_with(stamp.as_str()));
        assert!(listless.asks_more(&all, &reaches, false).is_some());
        assert!(may || self.intact(file).is_err() || !self.row_spellings().any(&such));
        assert!(read_head(&dir.join("None.oantt")).is_err());
        assert!(ReadsIn::decode(&blob[..blob.len() - 1]).is_err_and(|e| e.contains("cut short")));
        assert!(ReadsIn::decode(&longer).is_err_and(|e| e.contains("1 stray byte")));
        assert!(shown.slots.is_empty());
        assert!(shown.stand("M.a M.a.b") && !shown.stand("M.a.b M.a"));
        assert!(sites_fit(&iface(&[[0, 10]]), at_byte(0), &holds).is_err());
        assert!(sites_fit(&iface(&[[0, 1], [4, 7], [7, 9]]), at_byte(0), &holds).is_ok());
        assert!(sites_fit(&iface(&[[0, 1]]), at_byte(u32::MAX), &|_| true).is_err());
        assert!(sites_fit(&iface(&[[0, 4294967296]]), at_byte(0), &|_| true).is_err());
        assert!(sites_fit(&iface(&[[4, 0]]), at_byte(0), &holds).is_err());
        assert!(sites_fit(&serde_json::json!({}), at_byte(0), &holds).is_err());
        assert!(sum("--@ head ").starts_with("xxh64:") && sum("--@ digest ").starts_with("xxh64:"));
        assert!(unidentified.is_none(), "{stamp}: {unidentified:?}");
        assert!(unowned.asks_more(&all, &reaches, false).is_some());
        assert!(why.contains("after the head line"), "{why}");
        assert!(why.contains("before the head line"), "{why}");
        assert!(why.contains("bytes after the head line"), "{why}");
        assert!(why.contains("the head line is cut short"), "{why}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((&o["kind"], &o["part"]), (&json!("part"), &json!(3)));
        assert_eq!((&o["source"], &o["tables"]), (&Value::Null, &Value::Null));
        assert_eq!((h.head_intact(&bytes), h.intact(&bytes)), (Ok(()), Ok(())));
        assert_eq!((reads.len(), copied.len(), reads.is_empty()), (5, 5, false));
        assert_eq!((says("a"), says("h")), (hidden.clone(), hidden));
        assert_eq!(again, kernel_build());
        assert_eq!(alone(&h.content, &bytes), Some(shown));
        assert_eq!(back, [reads[1].clone(), reads[0].clone()]);
        assert_eq!(build_is_identified(), parts["bid"].is_string());
        assert_eq!(e, format!("format 12, this build reads {FORMAT}"));
        assert_eq!(h.asks_more(&all, &reaches, false), None);
        assert_eq!(h.intact(&bytes), Ok(()));
        assert_eq!(h.items_body(&bytes), b"ITEMS");
        assert_eq!(h.notes.as_deref(), Some(&noted[..]));
        assert_eq!(h.reads, ReadsSection::Incomplete);
        assert_eq!(h3.notes.as_deref(), Some(&noted[..]));
        assert_eq!(hashes.len(), all.len());
        assert_eq!(header.json(&file), Ok(Value::Object(expected)));
        assert_eq!(Header::parse(&file(None)).unwrap().notes, Some(Vec::new()));
        assert_eq!(kinds(&h.notes.as_ref().unwrap()[2]), NoteKind::ALL);
        assert_eq!(kinds.len(), LINE_KEYS.len());
        assert_eq!(line.matches('\n').count(), 1, "{line}");
        assert_eq!(o["sections"]["items"], json!(5));
        assert_eq!(o["tables"], json!({"pub": "o", "all": "w"}));
        assert_eq!(one.hash(), one.clone().hash());
        assert_eq!(over(&["lib.A", "lib.B"]), over(&["lib.B", "lib.A"]));
        assert_eq!(parts["format"], json!(FORMAT));
        assert_eq!(parts["src"], json!(SOURCE_STAMP));
        assert_eq!(parts["version"], json!(env!("CARGO_PKG_VERSION")));
        assert_eq!(places.len(), 2, "{places:?}");
        assert_eq!(read(b"#!/bin/sh\n".to_vec()), None);
        assert_eq!(read(file(&[(4, &[(b"GNU\0", 3, b"")])])), None);
        assert_eq!(read(file(&[(4, &[(b"XYZ\0", 3, id)])])), None);
        assert_eq!(read(file(&[(4, &[])])), None);
        assert_eq!(read(file(&[])), None);
        assert_eq!(read(long), None);
        assert_eq!(read(mixed).as_deref(), Some("abcd01"));
        assert_eq!(read(other), None);
        assert_eq!(read_head(&path).expect("read"), cut);
        assert_eq!(resealed(&first), Some(first));
        assert_eq!(says(""), all_it_passes_on);
        assert_eq!(says("N"), a_module);
        assert_eq!(says("x"), Spelled::default());
        assert_eq!(shown, Shown::of_reads(&handed_out));
        assert_eq!(shown.hash_of(ReadKind::Iface, "M.x"), None);
        assert_eq!(Shown::default().hash_of(ReadKind::Scope, "M.a"), None);
        assert_eq!(shows.says("all x"), crate::records::NAME_FREE);
        assert_eq!(shows.says("pub x"), one.hash());
        assert_eq!(shows.says("pub y"), crate::records::NAME_FREE);
        assert_eq!(spelled(&table, &globals, &none, ""), Spelled::default());
        assert_eq!(Spelled::default().hash(), crate::records::NAME_FREE);
        assert_eq!(spellings(&none).into_iter().collect::<Vec<_>>(), ["a"]);
        assert_eq!(stated_format(b"--@ antt-source-only 43\n"), Some(43));
        assert_ne!(over(&["lib.A", "lib.B"]), over(&["lib.A"]));
        at + line.expect("the line ends") + 1
        at.is_a_place_of(src, self.handles.len())
        at_least: gl.level_bounds.iter().map(at_least).collect(),
        axiom: gl.axiom,
        axiom: row.axiom,
        axioms: Some(m.axioms.clone()),
        axioms_under: m.axioms_under,
        back: e.back,
        before[text.find("--@ source s").expect("a source line") + "--@ source ".len()] ^= 1;
        begins: &begins,
        behind[interface_at + "--@ interface {\"".len()] ^= 1;
        beside_a_child: _,
        beside_a_child: exports.map_or(Vec::new(), |e| e.beside_a_child.clone()),
        block_in: _,
        blocks.push([whole.outside().into(), whole.into()]);
        blocks: (gl
        blocks: blocks().map(block).collect(),
        body.extend_from_slice(&blob);
        bool,
        BuiltIn {
        ByNeed<'_>,
        bytes,
        bytes.truncate(end);
        bytes: &[u8],
        bytes: &[u8],
        bytes: max_bytes,
        bytes: sealed(&out, &[]),
        bytes: sealed(&out, &bytes[pos..]),
        bytes: sealed(&out, &bytes[pos..]),
        bytes_alone: false,
        const PT_NOTE: u32 = 4;
        content,
        content,
        content: content.clone(),
        content: own?,
        content: own?,
        crate::cst::Assoc::Left => rows::Assoc::Left,
        crate::cst::Assoc::Non => rows::Assoc::Non,
        crate::cst::Assoc::Right => rows::Assoc::Right,
        crate::hash::fit(&mut bytes);
        crate::hash::fit(&mut it.written);
        crate::hash::fit(&mut self.asked);
        crate::hash::fit(&mut self.paths);
        crate::hash::fit(&mut self.saw);
        crate::hash::fit(&mut shown.names);
        crate::hash::fit(&mut shown.text);
        crate::incr::out_of_order(names, place).is_none()
        crate::incr::reuse::decode_skipped_over(line, src, self.handles.len())
        crate::incr::reuse::is_an_axiom,
        damaged[h.body_start] ^= 1;
        declarations: m.declarations,
        declared["kind"]
        decls
        Default::default(),
        Default::default(),
        defs(self) == defs(other) && datas(self) == datas(other) && records(self) == records(other)
        derived: derived.collect(),
        derived_answers(g, &sd)?;
        derived_answers(g, sd).map_err(unfit)?;
        determined: gl.determined.iter().map(|it| it.map(determined)).collect(),
        determined: row.determined.into_iter().map(|it| it.map(how)).collect(),
        directory: directory_blob.len(),
        e.kind,
        else {
        entry.map(|(_, hash)| *hash)
        entry[RESTS_ON_KEY] = json!(axiom.depends_on_axioms);
        env!("CARGO_PKG_VERSION"),
        Err((hidden, _)) => hidden.as_ref().ok()?.as_ref(),
        Err(e) => (globals, Err(Refused::PartWay(format!("interface: {e}")))),
        export_answers(&row.spelling, table.whether_it_waits_or_not(global))?;
        export_answers(&stated_spelling(e, &i.spelling), table.get(i.global)).map_err(unfit)?;
        exports
        exports
        exports.outside().with_hidden_blocks_shut()
        exports: &ModuleExports,
        exports: m.exports,
        exports: own.iter().map(export).collect(),
        f.write_str("ItemEncoder")
        false
        false => {
        file,
        file.len() >= self.0.body_start && file.starts_with(kept)
        file.read_exact(&mut notes).ok()?;
        file.seek(SeekFrom::Start(at)).ok()?;
        file: &[u8],
        file: &[u8],
        file: _,
        fixity: i.fixity.as_ref().map(fixity_row),
        fixity: i.fixity.as_ref().map(fixity_row),
        fixity: it.fixity.map(fixity_of),
        fixity: l.fixity.as_ref().map(fixity_row),
        for ((r, place), copy) in reads.with_owners_places().zip(&copied) {
        for (at, name) in names.iter().enumerate() {
        for (d, suffix) in trio {
        for (entry, shown) in [
        for (entry, shown, expected) in [
        for (from, to, says) in [
        for (it, _, mentions) in &nodes {
        for (key, gives) in [("passes", false), ("applies", true)] {
        for (key, was) in self.derived.into_iter().rev() {
        for (key, was) in self.derived_for.into_iter().rev() {
        for (key, was) in self.fields.into_iter().rev() {
        for (kind, _) in LINE_KEYS {
        for (line, called, is_one) in lines {
        for (more, says) in [
        for (p, d) in helpers {
        for (row, taken_at) in rows {
        for (runs, (from, to)) in self.runs.iter_mut().zip(from.into_iter().zip(to)) {
        for (spelling, module, public, beside) in &self.passed_on {
        for align in [4, 8] {
        for at in 0..self.names.len() {
        for bad in [
        for c in &d.cons {
        for cut in 0..mark.len() {
        for cut in [0, 10, 64, 100, whole.len() - 1] {
        for d in h.notes.as_deref().unwrap() {
        for entry in list {
        for from in 0..121 {
        for item in items {
        for line in (self.seen().filter(states_one)).filter(|line| to_be_held(&line.module)) {
        for line in [
        for line in file[..*body_start].split(|&b| b == b'\n') {
        for name in ["M", "M.a", "M.a.b", "M.ab", "M.b", "pub a", ""] {
        for none in [
        for other in [
        for other in [
        for other in [
        for padding in lengths {
        for row in &self.names {
        for row in &t.modules {
        for s in &d.sorts {
        for shown in [shown.clone(), Shown { slots, ..shown }] {
        for t in std::iter::once(view).chain(view.blocks().map(|it| &**it.0)) {
        for text in [
        format!(
        format!(
        format!("--@ kernel {}\n", kernel_id())
        format!("it cannot open its own executable to read the build id (/proc/self/exe: {e}). antt finds its executable through /proc, as on Linux: on a system without it there is no cache")
        g,
        g,
        g.lookup(n)
        g: &'g Globals,
        g: &'g Globals,
        g: &'g Globals,
        g: &Globals,
        global: local(i.global),
        GlobalKind::Bundle => rows::Kind::Bundle,
        GlobalKind::Con { sort } => rows::Kind::Con { sort: local(sort) },
        GlobalKind::Def => rows::Kind::Def,
        GlobalKind::Field {
        GlobalKind::Lifted => rows::Kind::Lifted,
        GlobalKind::Record => rows::Kind::Record,
        GlobalKind::Set => rows::Kind::Set,
        GlobalKind::Sort => rows::Kind::Sort,
        GlobalKind::Tactic(..) => rows::Kind::Def,
        globals,
        globals.push((declared, global_row(g, table, gl)?));
        globals: &Globals,
        groups: m.groups,
        h.bytes(&[u8::from(*public)]);
        h.bytes(&[u8::from(self.hidden)]);
        h.bytes(&marks.map(u8::from));
        h.bytes(b"antt-spelled-1");
        h.bytes(imp.spelling.as_bytes());
        h.bytes(module.as_bytes());
        h.bytes(passes_held(table, g, &denoted.taken_at).as_bytes());
        h.bytes(self.denotes.as_bytes());
        h.bytes(self.fixity.as_bytes());
        h.bytes(self.kind.as_bytes());
        h.bytes(self.passes.as_bytes());
        h.bytes(spelling.characters().as_bytes());
        h.bytes(stated_name(denoted).as_bytes());
        h.bytes(syntax.as_bytes());
        h.bytes(written.as_bytes());
        h.finish()
        h.u64(self.names.len() as u64);
        h.u64(self.passed_on.len() as u64);
        handles: m.handles.to_vec(),
        has_file: &impl Fn(&str) -> bool,
        has_file: &impl Fn(&str) -> bool,
        has_file: impl Fn(&str) -> bool,
        has_file: impl Fn(&str) -> bool,
        hashed: bool,
        hashed: bool,
        Head(&self.0)
        Head(self)
        header.intact(&bytes)?;
        header.interface().map(|it| InterfaceRead {
        header.interface.take();
        header: &Header,
        Header::default().parsed_on(None, bytes, 0, (false, false))
        Header::default().parsed_on(None, bytes, 0, (head_alone, true))
        Header::parse(&bytes).map(|header| (bytes, header))
        Header::parse_as(bytes, false)
        Header::parse_as(head, true).map(HeadAlone)
        held.into_iter()
        held.sort_by_key(|(_, d)| d.unfold_rank);
        hidden.extend(left_out);
        hidden: _,
        hidden: t.hidden.has(spelling),
        holed: Option<&[String]>,
        holes: Some(m.holes.clone()),
        home: home_of_row(table, e.member, &table.stable_name(g, e.member)),
        home: home_of_row(table, i.global, &table.stable_name(g, i.global)),
        home: matches!(kernel, KernelRef::Set | KernelRef::Unadmitted).then(|| prefix.into()),
        how: (bool, bool),
        How::ByArguments(told) => rows::Determined::ByArguments(told.bits()),
        How::ByResult => rows::Determined::ByResult,
        identity: _,
        ids.filter_map(|id| g.datas().get(id as usize))
        ids.filter_map(|id| g.records().get(id as usize))
        if !(listed.last()).is_some_and(|parent| module.starts_with(&format!("{parent}."))) {
        if !bytes.starts_with(&self.head.1) {
        if !matches!(gl.kernel, KernelRef::Unadmitted) {
        if !matches!(global.kernel, KernelRef::Unadmitted) {
        if !row.unfoldable {
        if !row_site(gv, origin).is_ok_and(holds) {
        if !saw.is_empty() {
        if !self.slots.is_empty() {
        if !tails.keys().eq(ap.keys()) {
        if (kinds.insert(name.clone(), kind.clone())).is_some_and(|it| !plain || it != kind) {
        if *self == nothing {
        if *source_only {
        if apart {
        if at == met.len()
        if crate::incr::reuse::is_an_axiom(d) {
        if globals.tail().is_empty() {
        if instance {
        if items == 0 {
        if kind == NT_GNU_BUILD_ID && notes[name..name + name_len] == *b"GNU\0" && !id.is_empty() {
        if kind.as_str() != Some("CoveredName") {
        if let (Some(path), (bytes, true)) = (&self.path, &mut self.has) {
        if let Some(hash) = hash {
        if let Some(held) = iface.items.iter().find(|it| is_held(it, globals)) {
        if let Some(id) = (paddings.iter()).find_map(|to| build_id_among(&notes, *to)) {
        if let Some(key) = field_of {
        if let Some(line) = self.imports.iter().find(|line| !has_file(&line.module)) {
        if let Some(line) = self.saw.iter().find(|line| !has_file(&line.module)) {
        if let Some(path) = self.path.as_ref().filter(|_| std::thread::panicking()) {
        if let Some(rows) = late.remove(&path) {
        if let Some(shelf) = shelf {
        if let Some(text) = &self.with_tactics {
        if let Some(u) = undo.as_deref_mut() {
        if let Some(why) = misfit(scope_globals.get(*g), &row_entry(gv, file, origin, &gid)?) {
        if line.starts_with("--@ limits ") {
        if line.starts_with("--@ reaches ") || line == "--@ reaches\n" {
        if lists
        if matches!(gl.kernel, KernelRef::Unadmitted) && !in_part {
        if n.starts_with(&prefix) {
        if out.len() == before {
        if pattern {
        if segment != PT_NOTE || size > 1 << 16 {
        if self.interface_line.is_some() && self.interface().is_none() {
        if self.kernel != kernel_id() {
        if self.made_under.is_empty() || self.made_under.iter().any(|made| made.within(run)) {
        if self.part.is_none() && self.at_its_turn().reaches != reaches {
        if self.part.is_none() && self.source != source_hash {
        if self.part.is_some() {
        if self.reads == ReadsSection::Incomplete {
        if self.unowned && !hashed {
        if stated.is_none_or(|stated| file.len() < stated) {
        if trio.iter().any(|(d, _)| d.is_some()) != trio.iter().all(|(d, _)| d.is_some()) {
        if whole && head.rests_on().is_empty() {
        iface,
        iface.lacks.map_err(nothing)?;
        imp: &crate::scope::Import,
        imports,
        imports_written: Some(m.imports_written.to_vec()),
        in_part,
        index,
        index.catch_up(table, g);
        index: &mut crate::incr::NameIndex,
        instance: gl.instance,
        instance: row.instance,
        interface: Option<&Value>,
        interface_line: Some(interface_line.as_bytes().into()),
        interned: _,
        it.interface = Default::default();
        it.lines_gone = true;
        it.written.retain(|(_, way)| way.is_some());
        ItemEncoder(antt_text::binary::encode_with)
        ItemRef::Data(x) => &g.data(x).expect("admitted").sorts[0].name,
        ItemRef::Data(x) => g.data(x).map(|x| x.mentions.clone()),
        ItemRef::Def(d) => &g.def(d).expect("admitted").name,
        ItemRef::Def(d) => g.def(*d),
        ItemRef::Def(d) => g.def(d).map(|x| x.mentions.clone()),
        ItemRef::Record(r) => &g.record(r).expect("admitted").name,
        ItemRef::Record(r) => g.record(r).map(|x| x.mentions.clone()),
        items: &items,
        items: items.len(),
        items: loader.brought - before.0,
        items_resting: m.items_resting,
        kernel,
        kernel: kernel_id(),
        kernel_build()
        KernelRef::Con(c) => StandsFor::Con {
        KernelRef::Def(d) => StandsFor::Def(g.def_name(d).to_string()),
        KernelRef::Field(d) => StandsFor::Field(g.def_name(d).to_string()),
        KernelRef::Record(r) => StandsFor::Record(g.record_name(r).to_string()),
        KernelRef::Sealed(d) => StandsFor::Sealed(g.def_name(d).to_string()),
        KernelRef::Set => StandsFor::Set,
        KernelRef::Sort(s) => StandsFor::Sort {
        KernelRef::Tactic(_) => {
        KernelRef::Unadmitted => StandsFor::Unadmitted,
        KernelRef::Waiting(_) => {
        kind,
        kind: crate::records::ReadKind,
        kind: crate::report::DeclKind,
        kinds.dedup();
        kinds.sort();
        lacks_rows: t.hidden.lacks_rows(),
        late_modules_named(rows, (self.seen, loader.looks_up_late, sets_wait_in), table)
        lends: gl.lends.iter().map(lent).collect(),
        lends: row.lends.into_iter().map(listed).collect(),
        let ((path, spelling), wanted) = (apart(row.spelling), row.of);
        let (_, at) = (self.0.head.as_ref()).expect("a file with a body has a head line");
        let (bytes, mut header) = self.whole()?;
        let (data, sort) = (data_named(&row.data)?, row.sort);
        let (exports, origin) = (Some(exports), Default::default());
        let (file, module) = (site.file, crate::scope::ModuleId(module));
        let (h, hex) = (Digest([7; 32]), "07".repeat(32));
        let (head, bodyless) = (header.head(), lists(&header.axioms) || lists(&header.holes));
        let (head_at, interface_at) = (
        let (holes, axioms) = (
        let (home, stated) = (home.filter(|it| it.1 == row.home / 4), row.home);
        let (items, shows) = (rest.items.map_err(nothing)?, rest.shows);
        let (k, header) = (self.k, &self.header);
        let (key, path) = (Self::first_line(), dir.join(Self::FILE));
        let (kind, at, spelling, module, names, through) = match v.as_array()?.as_slice() {
        let (kind, hash) = (r.kind.word(), r.hash.to_hex());
        let (made, run) = (self.made_under.last()?, made_under(limits));
        let (module, block_in, beside_a_child) = match path.is_empty() {
        let (mut from, mut to) = (0, self.names.len());
        let (mut with_lower, mut with_upper) = (0, 0);
        let (name, kind) = (
        let (name_len, len, kind) = (u32_at(p)?, u32_at(p + 4)?, u32_at(p + 8)?);
        let (names, sealed, ..) = all.entry(path).or_default();
        let (names, sealed, rows, mut hidden) = all.remove(&path).unwrap_or_default();
        let (number, summands) = least.summands();
        let (path, hidden) = (e.block_path().expect("a block's"), e.hidden.iter());
        let (path, spelling) = apart(row.0.spelling.clone());
        let (path, spelling) = apart(row.spelling);
        let (pattern, instance) = (global.pattern, global.instance);
        let (segment, at, size, align) = (
        let (sources, exe) = stamp.rsplit_once(".bid-").expect(stamp);
        let (stamp, unidentified) = build_stamp();
        let (start, end) = (place(start)?, place(end)?);
        let (table, globals) = (
        let (waiting_before, sets) = (table.waiting_so_far(), self.hashes_of_sets(loader));
        let [all, interface, items] = Self::under(&self.had, &self.key)?;
        let [start, end] = at.as_array()?.as_slice() else {
        let _ = std::fs::remove_dir_all(&dir);
        let a_module = Spelled {
        let again = match parts["bid"].as_str() {
        let again = refreshed(&with(&line), &["Prim".to_string()]).expect("refreshed");
        let all = [
        let all = named_read(true, "");
        let all = |_: &str| true;
        let all = |_: &str| true;
        let all_it_passes_on = Spelled {
        let alone = |content: &str, file: &[u8]| {
        let ap: std::collections::BTreeMap<u32, DefId> = (row.ap.iter())
        let at = 64 + 2 * 56 + 4;
        let at = |start, end| Span { start, end };
        let at = |start, end| {
        let at_byte = |byte: u32| crate::span::Origin { byte, ticket: 0 };
        let axiom = stated.axiom;
        let axioms = (axioms.into_iter())
        let axioms = without_a_body(axioms, "axioms", crate::incr::reuse::is_an_axiom)?;
        let back = h.parsed_reads(&f).expect("decodes").expect("complete");
        let bad = format!("--@ antt-checked {FORMAT}\n--@ reads complete 1 9\n--@ body 4\nABCD");
        let before = out.len();
        let beside = |item: &str| Spelled {
        let blob = encode_reads(&[
        let blob = reads.map(encode_reads);
        let body = antt_text::binary::encode(g, &items, &data_sig).ok()?;
        let body = blob.unwrap_or_default();
        let body_hash = hashes.body_hash(id).expect(held);
        let bodyless = bodyless(&format!("{module}."), holed);
        let build_id: Note<'_> = (b"GNU\0", 3, id);
        let bytes = (self.at.bytes()).map_err(|e| format!("it can no longer be read: {e}"))?;
        let bytes = sealed(&lines, &[b"ITEMS", &list[..]].concat());
        let bytes = sealed(&lines, b"BODY");
        let bytes = std::fs::read(&path).expect("read");
        let call = |it: &TacticCall| {
        let calls = |all: &Vec<_>| all.iter().map(call).collect::<Result<Value, String>>();
        let content = content_hash("sha256:all", &shows);
        let contents = pad(name.checked_add(name_len)?)?;
        let copied = reads.owned();
        let covered = crate::scope::Covered {
        let covers = passes.iter().filter(|row| row.whole().is_none());
        let cut = &bytes[..bytes
        let data_sig = |x| table.data_sig(x).cloned();
        let datas = |own: &Own| own.datas(g).map(|d| d.id).collect::<Vec<_>>();
        let datas: Vec<DataId> = own.datas(g).map(|d| d.id).collect();
        let decl = |v: &Value| -> Option<NotedDecl> {
        let declared = &interface["globals"][row["global"].as_u64()? as usize];
        let declared = rows::Declared {
        let def = |id: DefId| g.def_name(id).to_string();
        let defs = |own: &Own| own.defs(g).map(|(id, _)| id).collect::<Vec<_>>();
        let dir = std::env::temp_dir().join(format!("antt-read-head-{}", std::process::id()));
        let e = Header::parse(&with("")).unwrap_err();
        let e = Header::parse(&with("--@ notes []\n--@ notes []\n")).unwrap_err();
        let e = Header::parse(old).unwrap_err();
        let e = sites_fit(&iface(&[[0, 1], [4, 7]]), at_byte(1), &holds).unwrap_err();
        let earlier = |(q, n)| (q < p).then_some((LevelParam(q), n));
        let early = text.replacen("--@ head ", "--@ interface {}\n--@ head ", 1);
        let end = bytes[pos..]
        let end = bytes[pos..]
        let end = self.head().ends_at(&bytes);
        let entry = self.0.iter().find(|(tag, _)| *tag == kind.tag());
        let entry = |kind, name: &str, hash: u8| Read {
        let entry: &GlobalEntry = scope_globals.get(gid);
        let exp = |m: &str, whole: bool| (m == "lib.X" && !whole).then(|| EXP.to_string());
        let exp = |m: &str, whole: bool| (m == "lib.X" && !whole).then(|| EXP.to_string());
        let expected: serde_json::Map<String, Value> = ([first, second, third].iter())
        let exports = std::panic::catch_unwind(rows).unwrap_or_else(|unwinding| {
        let f = file(None);
        let f = file(None);
        let f = file(Some(&[
        let f = file(Some(&[rd(ReadKind::Body, "lib.X.fine")]));
        let f = file(Some(&[rd(ReadKind::Body, "lib.X.stale")]));
        let f = file(Some(&reads));
        let fewer = lines.replace(
        let field_of = match kind {
        let file = file_with("", b"");
        let file = file_with("--@ novel x\n", b"");
        let file = sealed(&fewer, &[b"ITEMS", &shows[..]].concat());
        let file = sealed(&lines, &[b"ITEMS", &shows[..], &reads[..]].concat());
        let file = |line: &str, body: &[u8]| {
        let file = |segments: &[(u64, &[Note<'_>])]| -> Vec<u8> {
        let fileless = self.seen().find(|line| !has_file(&line.module))?;
        let first = file("source a", b"x");
        let first = json!({
        let from = (((hash >> 32) * slots as u64) >> 32) as usize;
        let from = at
        let from = at
        let g = file(Some(&[
        let gl = table.get(gid);
        let global = (other(table, &wanted))
        let global = gid(row.global)?;
        let global = global_of(stated, (kind, site), (kernel, set), &prefix)?;
        let GlobalEntry {
        let h = Digest([7; 32]);
        let h = Digest([7; 32]);
        let h = Header::parse(&before).expect("it parses");
        let h = Header::parse(&behind).expect("it parses");
        let h = Header::parse(&bytes).expect("it parses");
        let h = Header::parse(&bytes).expect("it parses");
        let h = Header::parse(&f).expect("parses");
        let h = Header::parse(&f).expect("parses");
        let h = Header::parse(&f).unwrap();
        let h = Header::parse(&f).unwrap();
        let h = Header::parse(&f).unwrap();
        let h = Header::parse(&f).unwrap();
        let h = Header::parse(&file(None)).unwrap();
        let h = Header::parse(&with(&line)).expect("parses");
        let h = Header::parse(lying.as_bytes()).expect("parses");
        let h = self;
        let h2 = Header::parse(&with(&format!(
        let h3 = Header::parse(&again.bytes).expect("the refreshed file parses");
        let handed_out = h.parsed_shows(&bytes).expect("the list reads back");
        let hash = (shown.flatten().filter(|_| kernel == KernelRef::Set))
        let hash = antt_terms::store::FixedState::default().hash_one(name);
        let hash = hash.filter(|_| !later.is_empty());
        let hash = hashes.data_hash(d.id).expect(held);
        let hash = hashes.record_hash(r.id).expect(held);
        let hash = sources.strip_prefix("src-").expect(stamp);
        let hashes: std::collections::BTreeSet<[u8; 32]> = all.iter().map(|s| s.hash().0).collect();
        let header = Header::parse(&file).expect("a header");
        let header = Header::parse(&file).expect("a header");
        let Header {
        let held = ids.filter_map(|id| Some((DefId(id), g.defs().get(id as usize)?)));
        let held = |(module, held): &(String, Option<SeenLine>)| {
        let helpers = |all: &[(usize, String)]| {
        let helpers = |all: &Vec<(usize, DefId)>| all.iter().map(|(p, d)| (*p, def(*d))).collect();
        let hex = "07".repeat(32);
        let hidden = Spelled {
        let holds = Vec::from_iter(rows.into_iter().flatten().filter_map(declared_json));
        let holds = |s: Span| s.holds_in(src);
        let holes = (holes.into_iter())
        let holes = without_a_body(holes, "holes", crate::incr::reuse::is_of_the_holes_line)?;
        let home = (may_wait.then(|| table.by_need().late_home(&wanted))).flatten();
        let home = module_of_row(table, imp.global, &table.stable_name(g, imp.global)).len();
        let id = notes.get(contents..contents.checked_add(len)?)?;
        let id: &[u8] = &[0xab, 0xcd, 0x01];
        let ids = self.runs[0].iter().cloned().flatten();
        let ids = self.runs[1].iter().cloned().flatten();
        let ids = self.runs[2].iter().cloned().flatten();
        let iface = |spans: &[[u64; 2]]| {
        let iface_hash = hashes.iface_hash(id).expect(held);
        let index = &mut self.index;
        let inside = NotedDecl {
        let interface = interface.ok()?.to_string();
        let interface = interface_of(
        let interface = match (interface_line, self.interface()) {
        let interface: Value = serde_json::from_slice(interface).ok()?;
        let issued = [g.defs().len(), g.datas().len(), g.records().len()];
        let it = &mut self.0;
        let it = &mut self.stated;
        let item = match gl.kernel {
        let items = module_items(g, own, &|d| table.out_of_turn(d)).ok()?;
        let items_body = self.items_body(file);
        let json_of = |bytes: &[u8]| Header::parse(bytes).and_then(|h| h.json(bytes));
        let kernel = match &stated.stands_for {
        let key = (std::sync::Arc::clone(&name), kind.tag());
        let kinds = [
        let kinds = |d: &NotedDecl| d.noted.iter().map(|n| n.kind).collect::<Vec<_>>();
        let least = Level::from_summands(it.number, &summands?)?;
        let len = self.0.body_start;
        let lengths = [0usize, 1, 100]
        let lengths = format!("{module} {} ", texts[0].len());
        let line = &head[pos..line_end(head, pos)];
        let line = bytes[*at..].iter().position(|&b| b == b'\n');
        let line = format!("--@ notes {}\n", NotedDecl::line(&noted));
        let line = format!("{} {} {}\n", self.key, interface.len(), body.len());
        let line = std::str::from_utf8(&bytes[pos..end]).ok()?;
        let line = std::str::from_utf8(&bytes[pos..end]).ok()?;
        let lines = format!(
        let lines = format!(
        let lines = format!(
        let lines = format!(
        let lines = self.0.saw.iter().map(|line| &*line.module);
        let lines: [(_, &str, Is); 2] = [
        let lines: Vec<&SeenLine> = self.seen().collect();
        let lines: Vec<&SeenLine> = self.seen().collect();
        let list = (names.iter().step_by(2)).map(|name| entry(ReadKind::Scope, name, 1));
        let list = [
        let list = encode_reads(&[OwnedRead {
        let list = list.into_iter();
        let list: Vec<Read> = (texts.iter().enumerate().filter(|(at, _)| listed(*at)))
        let listed = &mut table.built_in_from_cache;
        let listed = |at: usize| at.is_multiple_of(3);
        let listless = Header::parse(&file(None)).unwrap();
        let lists = size_of_val(&self.names[..]) + size_of_val(&self.entries[..]);
        let lists = |line: &Option<crate::records::ReportJson>| {
        let loaded = load();
        let loaded = session.items().iter().filter_map(|item| match item {
        let longer = [&blob[..], b"x"].concat();
        let mark = format!("{SOURCE_ONLY_MARK} {FORMAT}\n--@ kernel k\n--@ source s\n--@ why w\n");
        let marked = String::from_utf8_lossy(&f).replace("--@ reaches", "--@ unowned\n--@ reaches");
        let marks = [
        let may = self.shows_in(file).map_or(true, shown);
        let may = |it: &GlobalId, imports: &dyn Fn(&str) -> bool| {
        let misfit = |s: Span| {
        let mut all = Vec::new();
        let mut before = bytes.clone();
        let mut behind = bytes.clone();
        let mut damaged = bytes.clone();
        let mut damaged = bytes.clone();
        let mut definition = |table: &mut Table, n: &str, sealed: bool| {
        let mut h = antt_text::hash::Sha256::new();
        let mut h = Xxh64::new();
        let mut held: Vec<_> = held.collect();
        let mut kinds: Vec<&[u8]> = Vec::new();
        let mut kinds: Vec<&str> = LINE_KEYS.iter().map(|(kind, _)| *kind).collect();
        let mut later = Vec::new();
        let mut lines = self.made_under().iter().filter(|made| made.within(run));
        let mut load = || {
        let mut long = whole.clone();
        let mut lying = String::from_utf8_lossy(&f).into_owned();
        let mut mixed = file(&[(4, &[(b"Ant\0", 1, b"abc"), build_id])]);
        let mut modules = Vec::new();
        let mut names = crate::scope::Exports::new(names);
        let mut notes = vec![0u8; size as usize];
        let mut object = json!({
        let mut other = whole.clone();
        let mut out = format!(
        let mut own = Own::default();
        let mut own = Own::default();
        let mut places: std::collections::BTreeMap<&str, usize> = Default::default();
        let mut plain = antt_text::hash::Sha256::new();
        let mut rest = bytes;
        let mut shown = Shown::default();
        let mut slots = vec![0; 2 * Some(self.names.len()).filter(|names| *names >= 16)?];
        let mut stated = stated?;
        let mut texts = vec![String::new()];
        let n = self.holes_stated();
        let name = &stated.name;
        let name = format!("{module}.{}", declared["name"].as_str()?);
        let name = p + 12;
        let name = row["of"].as_str().filter(|it| !it.contains(' '))?;
        let named = [
        let named = |k: usize| row.named[k].as_deref().map(def_named).transpose();
        let names = (0..).map(|n| format!("A.long.module.{n:08}"));
        let names = names.filter(|it| Shown::slots_for(it.as_bytes(), 160).next() == Some(159));
        let names = names_json(&interface, module);
        let names: Vec<String> = names.as_array()?.iter().map(text).collect::<Option<_>>()?;
        let names: Vec<String> = names.take(160).collect();
        let namespaces = scope_globals.namespaces(names.iter().map(|i| i.global));
        let none = view("lib.M", Vec::new(), &["a"]);
        let noted = self.notes.as_deref().unwrap_or(&[]);
        let noted = vec![
        let notes = (notes.iter().flatten())
        let notes = notes_line(&[NotedDecl::new(
        let nothing = encode_reads(&[]);
        let nothing = Spelled {
        let nothing = |why: String| (k, Refused::NothingAdmitted(why));
        let o = Header::parse(&file)
        let o = Header::parse(&part)
        let o = Header::parse(&whole)
        let of_a_part = (part.map(|_| crate::carried::rows_held(self, file))).transpose()?;
        let old = b"--@ antt-checked 12\n--@ kernel k\n--@ import X sha256:aa\n--@ body 0\n";
        let one = Spelled {
        let other = NameRow {
        let other_table = |m: &str, _: bool| (m == "lib.X").then(|| "sha256:44".to_string());
        let other_table = |m: &str, _: bool| (m == "lib.X").then(|| "sha256:44".to_string());
        let over = |imports: &[&str]| {
        let owned = |read, owner: Option<&str>| OwnedRead {
        let p = it.parameter;
        let paddings: &[usize] = if align == 8 { &[8, 4] } else { &[4] };
        let part = file_with("--@ part 3\n", b"APT3\0");
        let part_way = |why: String| (k, Refused::PartWay(why));
        let parts = kernel_parts(&kernel_id()).expect("this build's own line");
        let passes = table.passes_said(g, &m.table.taken_at);
        let passes_on = |rows: &[(&str, &str, bool)]| Spelled {
        let path = dir.join("M.oantt");
        let paths = (paths.iter())
        let place =
        let place = antt_text::digest::rank_read(5);
        let place = antt_text::digest::rank_read(place as u64);
        let place = |at: Span| match at.placed() {
        let place = |v: &Value| u32::try_from(v.as_u64()?).ok();
        let places = |all: &[Span]| {
        let plain = table.get(row).kind == GlobalKind::Def;
        let prefix = format!("{module}.");
        let public = row.public || !path.is_empty();
        let rank = |at: &u32| rank_of(&lines.get(*at as usize)?.module);
        let ranks = |x: Option<u64>, y: Option<u64>| {
        let reaches = ["Prim".to_string(), "lib".to_string()];
        let read = |bytes: Vec<u8>| build_id_of(&mut std::io::Cursor::new(bytes));
        let reads = (self.parsed_reads(file)?)
        let reads = [
        let reads = encode_reads(&[
        let reads = ReadsIn::decode(&blob).expect("decodes");
        let reads = self.reads_in(file).ok().flatten();
        let reads_line = match (&reads, &blob) {
        let records = |own: &Own| own.records(g).map(|r| r.id).collect::<Vec<_>>();
        let rest = TakenApart::of(&bytes, &header, None);
        let row = Import {
        let row = match declared.pop_front() {
        let row = match row {
        let row = match row.map_err(apart) {
        let row = ModuleRow {
        let row = NameRow {
        let row = row.or_else(|(place, why)| gid(place?).and(Err(why)))?;
        let row = row?;
        let row = row?;
        let row = table.whether_it_waits_or_not(global);
        let rows = (of_a_part.as_ref()).or_else(|| interface.get("globals")?.as_array());
        let rows = interface.and_then(|it| it["modules"].as_array());
        let rows = json!([{"kind": "sort", "name": "D", "private": true}, {"kind": {"con": 0}, "name": "c", "private": true}]);
        let rows = self.rows.as_ref().expect("not yet put aside");
        let rows = std::panic::AssertUnwindSafe(|| {
        let run = made_under(limits);
        let run = made_under(limits);
        let saw = std::mem::take(&mut it.saw);
        let says = |spelling: &str| spelled(&table, &globals, &t, spelling);
        let sd = crate::elab::derived::SortDerived {
        let seal = |file: &[u8]| seal_of(file).expect("the second line").to_vec();
        let second = json!({
        let sections = json!({
        let seen = |lines: &[SeenLine]| -> Vec<Value> {
        let set = (stated.set.iter().enumerate())
        let set = crate::elab::Members::and_later(set, later, &table.common.row_missed);
        let sets_wait_in = self.hashes_of_sets(loader).map(|_| &*self.module);
        let shown = h.shown(&bytes).expect("the list reads back");
        let shown = Shown::of_reads(&list);
        let shown = Shown::of_reads(&list);
        let shown = Shown::of_reads(&list.collect::<Vec<_>>());
        let shown = |list: ReadsIn<'_>| {
        let shows = (self.parsed_shows(file)?.iter())
        let shows = [Read {
        let shows = encode_reads(&[
        let shows = Shown::of_reads(&shows);
        let skipped = match skipped {
        let skipped = {
        let slipped = text.replacen("--@ interface ", "--@ saw X - -\n--@ interface ", 1);
        let slots = Vec::new();
        let Some((key, val)) =
        let Some((next, _)) = met.get(at) else { break };
        let Some(at) = self.place_of(name.as_bytes()) else {
        let Some(iface) = rest.interface else {
        let Some(iface) = self.interface() else {
        let Some(line) = &self.skipped else {
        let Some(mut reads) = self.reads_in(file)? else {
        let Some(site) = gl.site.span.relative_to(origin) else {
        let sources = SOURCE_STAMP;
        let span = |s: Span| {
        let span = |v: &Value| -> Option<Span> {
        let spans = noted
        let src = "data T ∀x";
        let src = "f : ∀ x";
        let stale = |reads: &ReadsIn<'_>| {
        let stale = |reads: &ReadsIn<'_>| {
        let stands = (stands.iter())
        let stated = (body_start.checked_add(*shows_bytes))
        let stated = std::mem::take(&mut self.stated);
        let Stated {
        let stated: Vec<String> = (self.made_under.iter().map(|made| made.in_words())).collect();
        let states_one = |line: &&SeenLine| line.tables.iter().any(Option::is_some);
        let sum = |key: &str| {
        let summands: Option<Vec<_>> = it.summands.into_iter().map(earlier).collect();
        let t = view("lib.M", vec![row], &["a", "h"]);
        let tagged = format!("--@ antt-checked {FORMAT}\n--@ reads complete 0 8 lib\n--@ body 0\n");
        let tails: std::collections::BTreeMap<u32, Vec<(usize, DefId)>> = (row.tails.iter())
        let takes = vec![shallow_exports_hash(table, g, t)];
        let text = String::from_utf8(bytes.clone()).expect("text");
        let third = json!({
        let ticket = Span::ticket(1).expect("a ticket");
        let told = table.tell_what_is_derived(scope_globals, SortRef { data, sort });
        let two = |[outside, whole]: [Option<&str>; 2]| json!({"pub": outside, "all": whole});
        let unowned = Header::parse(marked.as_bytes()).unwrap();
        let v: Value = serde_json::from_str(val).map_err(|e| format!("bad notes line: {e}"))?;
        let view = named_read(seen == Seen::Whole, "");
        let view = |module: &str, rows: Vec<ModuleRow>, hidden: &[&str]| ModuleExports {
        let walked = (walked.iter())
        let warnings = (warnings.iter())
        let was = table.derived.insert((data.0, sort), sd);
        let whole = !(bodyless || head.in_part() || loader.with_bodies.contains(&k));
        let whole = file(&[(4, &[build_id])]);
        let whole = file_with("", b"ITEMS");
        let whole = made(block, &blocks)?;
        let whole = part.is_none();
        let whole = || {
        let why = "its interface line is not cut out of the file as it was put in";
        let why = format!(
        let why = HeadAlone::parse(&bytes).expect_err("refused");
        let why = HeadAlone::parse(cut).expect_err("refused");
        let why = Header::parse(early.as_bytes()).expect_err("refused");
        let why = Header::parse(slipped.as_bytes()).expect_err("refused");
        let with = |change: &dyn Fn(&mut NameRow)| {
        let with = |line: &str| {
        let without = |gone: &'static str| move |m: &str| m != gone;
        let without = |m: &str| m != "lib.Y";
        let without_a_body =
        let without_a_body = |name: &str, status| {
        let written = &self.at_its_turn().written;
        let written = (written.iter())
        let written = self.0.written.iter();
        let written_by_this_build = *kernel == kernel_id();
        let x = (self.natives.iter().flatten()).find(|x| !enabled.contains(x))?;
        level_bounds: (row.at_least.into_iter().map(bound).collect::<Option<_>>())
        level_names: row.levels,
        levels: gl.level_names.clone(),
        library: m.library.to_string(),
        limits: &antt_terms::store::Limits,
        limits: &antt_terms::store::Limits,
        lines.chain(self.0.saw_modules.split_terminator(' '))
        lines.iter().map(held).collect::<Result<Vec<_>, _>>()
        lines.next().is_some_and(|it| it.bytes_alone) && lines.all(|it| it.bytes_alone)
        Lines<'_>,
        lists.note(line);
        loader.rows_wait(table, waiting_before);
        loader.some_rows_are_late |= exports.has_late_rows();
        loader: &crate::by_need::Loader,
        loader: &mut crate::by_need::Loader,
        long[at..at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        loop {
        lying = lying.replace("--@ reads complete 2 ", "--@ reads complete 3 ");
        made_under: m.made_under.clone(),
        match &self.module {
        match from_outside && !row.0.public {
        match g.def(d) {
        match g.lookup_data(n) {
        match g.lookup_data(n) {
        match home {
        match index.get(&gid) {
        match kernel == full {
        match kernel {
        match key {
        match key {
        match linker_build_id() {
        match row.kernel {
        match self {
        match self {
        match self.0.head.is_some() && !self.0.lines_gone {
        match self.0.insert(item) {
        match self.begins().find(|(name, did)| now(name) != *did) {
        match self.shows {
        match spans.filter_map(misfit).next() {
        match stale_read(&reads) {
        match written.iter().find(|(name, way)| now(name) != *way) {
        matches!(self, Validity::Unopened { .. } | Validity::StandsAsJudged)
        max_bytes,
        max_steps,
        may && self.row_spellings().any(&such)
        members.iter().enumerate().map(|(i, g)| (*g, i)).collect();
        met.entry(spelling)
        met.get(&**spelling) == Some(&true)
        mixed[64 + 56 + 48] = 8;
        module,
        module: &str,
        module: (t.modules.spelled(spelling))
        module: _,
        module: m.name.to_string(),
        module: ModulePrefix {
        module_of: m.module_of,
        modules,
        modules: modules().map(module).collect(),
        modules_denoted(self.rows.as_ref().expect("not yet put aside"), self.seen)
        mut self,
        name: &str,
        name: gl.name.clone(),
        name: it.name,
        name: l.name.clone(),
        name: row.name,
        name: String,
        name: table.stable_name(g, e.member).to_string(),
        named(*d, format!("ap_{}", con(*c)?))?;
        named(d, "discrete_by_fields".to_string())?;
        NameRow {
        NameRow::of(table, g, exports, imp).hash_into(h);
        names,
        names.push(Import {
        names: (t.names.named(spelling).iter())
        namespaces: _,
        natives: Some(m.natives.to_vec()),
        nodes,
        nodes.push((
        nodes.push((
        nodes.push((
        nodes: nodes as u64,
        None
        None
        None => "=".to_string(),
        None => (None, spelling),
        None => (None, spelling),
        None => (String::new(), spelling),
        None => antt_text::binary::Bodyless::Refused,
        None => e.message,
        None => GlobalId((first + i - ahead.len()) as u32),
        None => it.into(),
        None => t.module.as_str().into(),
        None => table.filled(m).is_some_and(|r| {
        None,
        noted: Vec<Note>,
        NotedDecl {
        NotWritten::NotReadBack(format!("its interface would not be read back: {why}"))
        now: &impl Fn(&str) -> Option<Spelling>,
        now: &impl Fn(&str) -> Option<Spelling>,
        object["asked"] = asked.iter().map(AskedOutside::json).collect();
        object["covers"] =
        object["holds"] = json!(holds);
        object["names"] = json!(names);
        object["not_had"] = json!(not_had);
        object["refused_declarations"] = json!(refused);
        object["skipped_declarations"] = json!(skipped);
        object["tactic_calls"] = json!(tactic_calls.as_ref().map(calls).transpose()?);
        of: stated_name(&m.table).into_owned(),
        of: table.stable_name(g, i.global).to_string(),
        Ok(())
        Ok(())
        Ok(())
        Ok(all)
        Ok(exports) => (
        Ok(HalfOpened {
        Ok(Loaded {
        Ok(object)
        Ok(ReadLate(header, rest, self.head, bytes.len()))
        Ok(row) => Some(&row.spelling),
        Ok(self)
        Ok(Shown::of(self.shows_in(file)?.iter()))
        Ok::<_, String>(ModuleExports {
        Option<&std::sync::Arc<crate::carried::shelf::Shelf>>,
        other[4] = 1; // (32-bit)
        out
        out.extend_from_slice(&body);
        over_parts: m.over_parts,
        own
        own
        own(n)?;
        own(n)?;
        own(n)?;
        own.add(first, issued.map(|n| n as u32));
        own: m.own,
        OwnedRead {
        p = pad(contents + len)?;
        parts.iter().for_each(|part| h.update(part));
        passed_on: (t.modules.iter().filter(|_| spelling.is_empty()))
        passes: m.passes.clone(),
        passes: passes(i),
        passes: passes(i),
        passes: passes.then(|| table.passes_said(g, &e.passes)),
        pattern: gl.pattern,
        pattern: row.pattern,
        places.get(module.as_str()).copied().ok_or_else(|| {
        plain.update(items_body);
        pos += line.len();
        pos = end;
        pos = end;
        pos: usize,
        private: gl.private,
        private: row.private,
        public,
        public: i.public && seen,
        public: i.public && seen,
        public: m.public && seen,
        reach,
        reaches: &[String],
        reaches: &[String],
        Read {
        read(text).ok_or_else(|| format!("passes {}", json!(text)))
        ReadKind::ConShared => {
        ReadKind::Named => {
        ReadKind::Named | ReadKind::RestsOn => {
        ReadKind::NameTaken
        ReadKind::Scope
        ReadKind::Scope
        ReadKind::Standing => o["names"] = r.name.split(' ').collect(),
        ReadKind::Standing => {}
        ReadKind::Standing if r.hash != NAME_TAKEN => return Err(damaged()),
        ReadKind::Standing if shown => {
        reads,
        reads.is_some_and(|reads| {
        refused: m.refused.to_vec(),
        ResourceLimit | Kernel(antt_terms::ErrorKind::ResourceLimit)
        rests_on: Some(m.rests_on.to_vec()),
        return &shelf.part.1.module;
        return (globals, Err(refused("no interface line".into())));
        return (globals, Err(refused(why)));
        return (globals, Err(Refused::NothingAdmitted(why)));
        return (globals, Err(refused_for(e, items == 0, refused)));
        return crate::carried::load(
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(NotWritten::ImportFromSource(module.clone()));
        return Err(NotWritten::NotReadBack(
        return Err(NotWritten::NotReadBack(
        return Err(NotWritten::NotReadBack(
        return Err(NotWritten::NotReadBack(
        return Err(NotWritten::NotReadBack(format!(
        return Err(NotWritten::NotReadBack(why.into()));
        return Err(NotWritten::RoundTrip(format!(
        return None;
        return None;
        return None;
        return None;
        return Ok(kept.rows);
        return Refused::AtLimit(
        return Some(None);
        return Spelled {
        return wrong(format!(
        rows: m.rows,
        rows: m.rows,
        rows::Assoc::Left => crate::cst::Assoc::Left,
        rows::Assoc::Non => crate::cst::Assoc::Non,
        rows::Assoc::Right => crate::cst::Assoc::Right,
        rows::at_the_blank(spelling).is_some() || gl.name.matches('.').count() > a_field.into();
        rows::AtLeast {
        rows::Derived {
        rows::Determined::ByArguments(bits) => How::ByArguments(Told::of_bits(bits)),
        rows::Determined::ByResult => How::ByResult,
        rows::Global::of_json(gv).map_err(|why| format!("the row `{}`: {why}", entry.name))?;
        rows::Kind::Bundle => GlobalKind::Bundle,
        rows::Kind::Con { sort } => GlobalKind::Con { sort: gid(sort)? },
        rows::Kind::Def => GlobalKind::Def,
        rows::Kind::Field {
        rows::Kind::Lifted => GlobalKind::Lifted,
        rows::Kind::Record => GlobalKind::Record,
        rows::Kind::Set => GlobalKind::Set,
        rows::Kind::Sort => GlobalKind::Sort,
        runs: _,
        scope_globals,
        scope_globals,
        scope_globals: &mut GlobalTable,
        sealed(&lines, &[items, &nothing[..], &nothing[..]].concat())
        sealed: _,
        seen: Seen,
        self
        self,
        self,
        self,
        self,
        self.0.asks_more(has_file, reaches, hashed)
        self.0.at_its_turn().imports_written.as_deref()
        self.0.begins().next().is_some()
        self.0.begins_as_before(now)
        self.0.body_start
        self.0.declarations
        self.0.head_intact(bytes)
        self.0.holes_stated() > 0
        self.0.in_part()
        self.0.items
        self.0.lines_gone
        self.0.natives.as_deref()
        self.0.not_for(limits)
        self.0.not_without(enabled)
        self.0.not_without_holes(allow_holes)
        self.0.notes.as_deref()
        self.0.notes_fit(src)
        self.0.order_holds(rank_of)
        self.0.over_parts
        self.0.part
        self.0.rests_on.as_deref().unwrap_or_default()
        self.0.saw_modules = Default::default();
        self.0.skipped_rows(src)
        self.0.source_only
        self.0.tactic_calls.as_deref()
        self.0.wants_more_of(limits)
        self.0.without_bodies(src)
        self.0.written_as_before(now)
        self.3
        self.at_its_turn().imports.iter().chain(&self.saw)
        self.has.0.extend(all);
        self.has.1 = true;
        self.hash_of(crate::records::ReadKind::Named, name)
        self.intact(file)?;
        self.is_of(source_hash)?;
        self.k
        self.key = sha256(
        self.not_for(limits)?;
        self.notes.is_none().then_some("notes")
        self.path.as_ref()?;
        self.reads_hold(file, apart, &stale_read)
        self.rows
        self.rows = None;
        self.rows = self.rows.take().or(parsed);
        self.stated = stated.parsed_on(version, bytes, pos, how, &mut self)?;
        self.tables_hold(&to_be_held, &table_of)
        self.takes.iter().for_each(|it| h.bytes(it.as_bytes()));
        self.text.len() + lists + size_of_val(&self.slots[..])
        self.under(name).hash(kind)
        self.valid_but_for_reads(source_hash, has_file, to_be_held, table_of)?;
        self.was_used = true;
        set,
        set: gl.set.iter().map(member).collect(),
        show(
        show(ReadKind::Body, std::sync::Arc::clone(&d.name), body_hash);
        show(ReadKind::Iface, std::sync::Arc::clone(&d.name), iface_hash);
        show(ReadKind::Iface, std::sync::Arc::clone(&r.name), hash);
        show(ReadKind::RestsOn, std::sync::Arc::clone(name), *hash);
        show(ReadKind::Standing, std::sync::Arc::clone(&d.name), place);
        shown
        shown.entries.reserve(list.size_hint().0);
        shown.insert(key, Read { kind, name, hash });
        shown.slots = shown.by_hash().unwrap_or_default();
        Shown::of(list.iter().map(|r| ReadRef {
        ShownUnder(&self.entries[from..self.names[at].entries_end])
        shows,
        shows: Option<std::sync::Arc<Shown>>,
        shows: shows_blob.len(),
        shows: Vec::new(),
        shows: Vec::new(),
        shows: Vec::new(),
        shut: !i.unfold,
        site,
        sites_fit(iface, Default::default(), &|s: Span| {
        skipped: Some(&m.skipped).filter(some).cloned(),
        Some(())
        Some((path, spelling)) => (path.to_string(), spelling.to_string()),
        Some((path, spelling)) => (Some(t.block_or_its_lack(path, t.whole)), spelling),
        Some((path, spelling)) => (t.block(path, t.whole), spelling),
        Some(d) => format!(
        Some(format!(
        Some(format!(
        Some(format!(
        Some(format!(
        Some(format!(
        Some(g) => *g,
        Some(item(row, name))
        Some(KernelRef::Set) => 2,
        Some(KernelRef::Tactic(_)) => 3,
        Some(KernelRef::Unadmitted) => 1,
        Some(loaded)
        Some(m.exports),
        Some(match () {
        Some(match Vec::from_iter(val.split(' '))[..] {
        Some(names) => antt_text::binary::Bodyless::Exactly(
        Some(no_file_of(&fileless.module))
        Some(path) => format!("{path} {it}").into(),
        Some(path) => format!("{} {path}", t.home()).into(),
        Some(shelf) => shelf.is_a_definition(m),
        Some(slots)
        Some(Spelling::OutOfReach(ways)) => (ways.iter()).fold("-".to_string(), |text, it| {
        Some(through) => through.text("").into_owned(),
        source: m.source_hash.to_string(),
        source_hash: &str,
        source_hash: &str,
        span: Span,
        spelling,
        spelling: stated_spelling(e, &i.spelling).into_owned(),
        spelling: stated_spelling(e, &i.spelling).into_owned(),
        spelling: stated_spelling(e, m.spelling.characters()).into_owned(),
        src,
        src,
        stack: _,
        stale_read: &impl Fn(&ReadsIn<'_>) -> Option<String>,
        stale_read: impl Fn(&ReadsIn<'_>) -> Option<String>,
        stands,
        stands_for: stands_for(g, &gl.kernel)?,
        stated.set = Vec::new();
        std::fs::create_dir_all(&dir).expect("a directory");
        std::fs::write(&path, cut).expect("written");
        steps: max_steps,
        syntax: _,
        table,
        table,
        table,
        table.data_sigs.extend(loaded);
        table.hashes(g),
        table.took_on_trust(module, came);
        table: &mut Table,
        table: &Table,
        table: &Table,
        table: denoted,
        table_of,
        table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
        table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
        table_of: &impl Fn(&str, bool) -> Option<String>,
        table_of: impl Fn(&str, bool) -> Option<String>,
        table_of: impl Fn(&str, bool) -> Option<String>,
        tables = line.strip_prefix(b"--@ exports ").or(tables);
        tables: [outside, whole_table],
        taken_at: _,
        taken_at: taken_at.collect(),
        TakenApart {
        takes,
        takes: (t.modules.iter().take_while(|_| spelling.is_empty()))
        takes: exports.map_or(0, |e| e.takes),
        telescope: (gl.telescope.iter().map(|b| b.as_ref().map(binder_row))).collect(),
        telescope: (row.telescope.into_iter().map(|it| it.map(binder_of))).collect(),
        texts.sort();
        tickets,
        tickets,
        to_be_held: &impl Fn(&str) -> bool,
        to_be_held: impl Fn(&str) -> bool,
        to_be_held: impl Fn(&str) -> bool,
        true => Ok(()),
        type Is = fn(&crate::session::DeclReport) -> bool;
        type Is = fn(&crate::session::DeclReport) -> bool;
        type Note<'a> = (&'a [u8], u32, &'a [u8]);
        u64_at(&head, 32)?,
        unfoldable: !e.sealed.contains(&i.global),
        unfoldable: gl.unfoldable,
        unfoldable: i.unfold,
        unfoldable: row.unfoldable,
        unused: m.unused.to_vec(),
        use antt_text::digest::RefNames;
        use antt_text::pool::{Pool, Schedule};
        use crate::elab::error::Limit;
        use crate::incr::reuse::{is_an_axiom, is_of_the_holes_line};
        use crate::records::{NAME_TAKEN, ReadKind::ModuleNamed};
        use crate::report::DeclKind;
        use crate::report::NoteKind;
        use crate::report::{DeclKind, NoteKind, Signature};
        use crate::scope::{ModuleRow, ModuleRows};
        use crate::session::{DeclReport, Status};
        use std::cmp::Ordering::{Equal, Greater, Less};
        use std::hash::BuildHasher;
        uses: used.iter().map(brought).collect(),
        usize::from(u16_at(&head, 54)?),
        usize::from(u16_at(&head, 56)?),
        Value::Array(
        version: Option<String>,
        walked: m.walked.to_vec(),
        way: it.way,
        way: l.way.clone(),
        while from < to {
        while rest.starts_with(b"--@ ") && !rest.starts_with(b"--@ body ") {
        whole: _,
        with_tactics,
        written(h)
        {
        {
        | (GlobalKind::Field { .. }, StandsFor::Field(it)) => it.strip_prefix(&prefix),
        | (GlobalKind::Lifted | GlobalKind::Bundle, StandsFor::Def(it))
        | (GlobalKind::Record, StandsFor::Record(it))
        | ReadKind::BeginsAPath
        | ReadKind::BeginsAPath => {
        | ReadKind::Body
        | ReadKind::Body
        | ReadKind::Brought
        | ReadKind::Brought => o["hash"] = r.hash.to_hex().into(),
        | ReadKind::ConShared
        | ReadKind::Entails
        | ReadKind::Entails
        | ReadKind::HeaderBrings
        | ReadKind::HeaderBrings
        | ReadKind::Iface
        | ReadKind::Iface
        | ReadKind::Instances
        | ReadKind::Instances
        | ReadKind::ModuleNamed
        | ReadKind::ModuleNamed
        | ReadKind::NameTaken
        | ReadKind::RestsOn => o["name"] = (&*r.name).into(),
        |at: usize| Some(u32::from_le_bytes(notes.get(at..at + 4)?.try_into().ok()?) as usize);
        |b: &[u8], at: usize| Some(u16::from_le_bytes(b.get(at..at + 2)?.try_into().ok()?));
        |b: &[u8], at: usize| Some(u32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?));
        |b: &[u8], at: usize| Some(u64::from_le_bytes(b.get(at..at + 8)?.try_into().ok()?));
        |what: String| -> Result<(), String> { Err(format!("the row `{}` {what}", gl.name)) };
        || crate::by_need::Directory::decode(header.directory_bytes(&bytes)).as_ref()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = entry_of(declared_as?, file, origin, &gid)?;
        } = self;
        } = stated;
        } => GlobalKind::Field {
        } => rows::Kind::Field {
        } else if line.starts_with("--@ body ") {
        } else if line.starts_with("--@ body ") {
        } else if line.starts_with("--@ digest ") || line.starts_with("--@ head ") {
        } else if line.starts_with("--@ digest ") || line.starts_with("--@ head ") {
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
        })
        })
        }))
        }),
        }),
        });
        });
        });
        });
        });
        });
        });
        });
        })?
        })?;
        },
        },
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
        };
        };
        };
        };
        };
        };
        };
        };
        }]);
        }];
    !it.name.contains(' ') && it.home % 4 != 1 && it.name.get(..it.home / 4) != Some(module)
    #[cfg(target_os = "linux")]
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
    &[ItemRef],
    &antt_text::binary::NodeLists,
    &build_stamp().0
    &dyn Fn(DataId) -> Option<antt_terms::data::DataSig>,
    (block.map_or(t, |it| it).names.waits(one)).is_some()
    (body, k): (&mut antt_text::binary::Opened, usize),
    (by_need, shelf, some_wait, lines): (
    (content_hash(whole.trim_end_matches('\n'), &list) == content).then_some(())?;
    (file, module): (FileId, &str),
    (first, count): (usize, usize),
    (globals.give_body(cache_grant(), d, read))
    (gv, id): (&Value, usize),
    (head, length): (&[u8], u64),
    (header.states_what_its_rows_lack()).map_err(NotWritten::NotReadBack)?;
    (it, scope_name): (&Global, &str),
    (k, module, rank, seen): (usize, &str, u64, Seen),
    (kernel, set): (KernelRef, crate::elab::Members),
    (kind, site): (GlobalKind, Site),
    (loader, loading): (&mut crate::by_need::Loader, crate::session::Loading),
    (members.chain(brought.map(|row| &row.of)))
    (module, rank): (&str, u64),
    (name, library, source): (&str, &str, &str),
    (Object(iface).items_named()).find(|n| is_held(n, g))
    (outcome, loaded_since(session, before))
    (outcome.err(), loaded_since(session, before))
    (rest, header): (TakenApart, &Header),
    (rows.modules.iter().flatten().flatten())
    (seen, some_wait, sets_wait_in): (Seen, bool, Option<&str>),
    (shows, bytes, [whole_table, content])
    (t.names.iter().map(|imp| imp.spelling.as_str()))
    (which, after): (&[(usize, u128, antt_text::binary::Part)], u128),
    )
    )
    )
    )
    ) -> impl Iterator<Item = &'g antt_terms::data::DataDecl> + 'g {
    ) -> impl Iterator<Item = &'g antt_terms::record::RecordDecl> + 'g {
    ) -> impl Iterator<Item = &str> {
    ) -> impl Iterator<Item = (DefId, &'g antt_terms::globals::Def)> + 'g {
    ) -> NameRow {
    ) -> NotedDecl {
    ) -> Option<()> {
    ) -> Option<antt_text::hash::Digest> {
    ) -> Option<crate::elab::error::Limit> {
    ) -> Option<crate::elab::error::Limit> {
    ) -> Option<Result<ModuleExports, String>> {
    ) -> Option<String> {
    ) -> Option<String> {
    ) -> Result<(), String> {
    ) -> Result<(), String> {
    ) -> Result<(), String> {
    ) -> Result<(), String> {
    ) -> Result<HalfOpened<'h>, crate::by_need::NotEntered> {
    ) -> Result<Header, String> {
    ) -> Result<Loaded, crate::by_need::NotEntered> {
    ) -> Result<usize, String> {
    ) -> Result<usize, String> {
    ) -> TakenApart {
    ) -> Vec<usize> {
    ) {
    ),
    );
    );
    );
    );
    );
    )?;
    )?;
    .collect();
    // ([`crate::incr::row_name`])
    // (a `use` line may bring an item into a named block, or out of one)
    // (a body that does not wholly decode admits nothing: `Session::load_items`)
    // (a constructor's name without its module, as `crate::elab::derived` cuts it)
    // (a constructor's stable name is two words)
    // (a file may hold rows only for the items in its body: checked before any is admitted)
    // (a later run sets aside a file whose notes do not fit its source, and says so only under
    // (a load numbers the definitions as they stand in the file)
    // (a place is counted over the definitions that are there: an id that was spent on something refused or withdrawn is
    // (a row denotes what the slice itself declares, what a `use` line brought from another module, or a tactic that its plug-in gives
    // (A row that was not admitted may be named like another, and readers go by the name. That is harmless between definitions that show alike.)
    // (an entry is 56 bytes; a table is a dozen or so)
    // (an item that is no axiom and rests on none has no entry)
    // (as a set: a step that has a library only as parts lists the same imports in another order, and `Reach::get` goes by name)
    // (AXIOMS: the bytes give back the items as the kernel holds them. So if those that it holds with no body are the declarations of the
    // (Behind a tactic's row stands code, which no file holds. Its plug-in gives the tactic anew in every run, and the session enters
    // (by place, those at one place in the line's order, as [`Header::without_bodies`] has them: the two roads give one order)
    // (for want of a body the check starts over, whatever has come)
    // (from outside, the spelling is all that is read of a row that is not `pub`)
    // (in an order that is the file's own, whatever numbers the session has for its modules)
    // (IN PART: what was not admitted is stated, and what is stated as skipped reads back)
    // (no two rows wait for one item: [`OneRowEach`] goes by the kernel's ids, and such an item has none yet)
    // (of two rows with one name a reader finds the one with the higher id, `crate::incr::NameIndex`: so that one is put
    // (the decoder gives one report for each entry of the line, in its order)
    // (the interface line is cut out as it was put in, so what it was written from stands for what it parses to)
    // (the items were read back above, before the header stood around them: what a load will cut out of the file is those bytes)
    // (the items: the body region but for the reads blob at its end)
    // (the scope checker knows a record's field as `f`, the elaborator's table as `R.f`)
    // (the writer puts only the module's own items in its file; the reader holds it to that)
    // (what the reader will hold the object to, held here first: a slice that does not pass is
    // a decode refusal says itself what did not read back; a kernel refusal names
    // A head mostly says nothing, and the parsed head shows that: the lines are read again, for their very words, only of one that says something.
    // A load installs what these bytes decode to unchecked, so they
    // A set's members, and what a `use` row denotes, are found by their stable names: the rows entered before this slice in
    // ANTT_CACHE_DEBUG: the module would quietly never be warm)
    // are read the way a load reads them (header framing, then antt-text's reader) before any
    // as prefix): an interface cannot bind a name of the module to another module's item
    // auxiliaries, projection functions and derived definitions among them —, data declarations,
    // caller can write them.
    // END of the body region (after the items), so that the graph builder's header parse and a
    // every kernel item the interface names must be THIS module's (its name carries the module
    // every name the body carries for the module's OWN items is under the module's name: refused
    // here, where an honest session could break it
    // in last)
    // index; data declarations and records by name too (their own indexes)
    // kernel names → ids: definitions by the kernel's name
    // module's table names it as it names a row that a `use` line brought: by its stable name, under "uses".)
    // names every row of the session); this slice's own rows in `own_rows`. The index must not see those while the
    // not written, and so never refused at a load)
    // nothing that a reader can see)
    // reader's eye both pass over them in one line
    // records), each after what it mentions, in their binary form (antt-text's `binary`)
    // slice may yet be rolled back.
    // stable names
    // the body: the kernel items the module admitted (definitions — the elaborator's own
    // the directory behind them (`crate::by_need`). Where each item begins is where the reader stood when it read the item back
    // the item, and is worth saying where it came from
    // the magic number, then the class (2: 64-bit) and the byte order (1: little-endian)
    // the module)
    // the reads: one header line saying how many and how many bytes, the bytes themselves at the
    // the row before it loads the module's file: `enter_given_tactics` in session/files.rs. So it is no row of the interface, and the
    // the rows of the module's table, under the empty path, and of each named block's
    // the session's index, brought up to date once, here (and only for a slice that lists a member or has a `use` row: it
    // two lines, the lines are true of the bytes. A run that leaves the file unopened has nothing else to go by.)
    // what it is an entry of
    // what the module's `use` lines brought, and the tactics that its plug-in gives it: rows entered before its own, found by their
    // what was read of it
    ///
    ///
    ///
    ///
    /// # Panics
    /// ([`crate::carried`], THE RULE), or had where the file was written, where the file is a lower step's.
    /// ([`crate::elab::around::Around::way_to`]). The answer may stand in the words of a note, which the file keeps. It hangs on the `deps` of the
    /// ([`crate::records::ReadKind::RestsOn`])
    /// ([`Header::is_a_place`]). A position is turned into a line and a column by
    /// ([`Header::is_a_place`], [`sites_fit`]; a source-only marker has no interface and fits). As
    /// (`--@ reaches`, format 23; `crate::elab::Table::reach`): all that a module-named read is judged by
    /// (`--@ saw`, format 23): the owners of what its reads name, and the modules whose tables are led into by a table that
    /// (`--@ unowned`, format 23): then the file is never judged apart from the session ([`Header::asks_more`])
    /// (`antt_text::binary::read_back`): a bug in antt's writer or reader, reported on every run
    /// (`has_file`). Then each read that has an owner is held to what that module's file shows ([`shows`]).
    /// (`None`: incomplete).
    /// (a group's declaration site before the group's origin, `crate::records`)
    /// (and exactly N bytes must follow it — a file cut short or grown is refused here, before its
    /// (steps, memory, the stack, the arena), which is no fault of the bytes: a check can cost
    /// [`ALL_OF_A_BLOCK`]: the hash of the block's table.
    /// [`crate::by_need::Making::axioms_under`]
    /// [`crate::records::ReadKind::Standing`] read of its definitions asks.
    /// [`crate::session::ModuleReport::tactic_calls`] (`--@ tactics`)
    /// [`Header::asked`]
    /// [`Header::not_had`]
    /// [`Header::notes_fit`] holds the notes'): each of a declaration that the body holds with no body, because it stands in by its
    /// [`Header::notes_fit`] refuses an offset past the source's end or inside a character; and
    /// [`Header::parse`] asks and that does not go by the interface, the digest or the body. A source-only mark has no
    /// [`Header::parse`])
    /// [`Header::parse`], or, with `head_alone`, the same of a file's head by itself ([`HeadAlone::parse`]).
    /// [`Header::parse`], with an empty interface line: the file's own is not copied ([`Stated::interface_in`]).
    /// [`Header::paths`]
    /// [`Header::reaches`]
    /// [`Header::stands`], each module by its name: one of `imports` or `saw`
    /// [`Header::tables_hold`] and [`Header::reads_hold`] decide.
    /// [`Header::tactic_calls`]
    /// [`Header::unowned`]
    /// [`Header::warnings`]
    /// [`Header::written`]
    /// [`kernel_parts`] gives back what [`kernel_id`] put together; a line of another form has no parts.
    /// [`ModuleExports::beside_a_child`] lists the row
    /// [`NameRow::kind`] of a row that denotes `global`.
    /// [`Object::items_named`]
    /// [`OwnedRead`]). Otherwise it asks them of the session, which holds all that the module reaches. (On either road a lower step's
    /// [`read_head`] gives a file's bytes up to the end of its head line, wherever that line falls among the blocks that are
    /// [`refreshed`] keeps the line.
    /// [`Shown::hash_of`] finds each entry of a list by its kind and name, and nothing under another kind or name. One name is the beginning of another, and
    /// [`Shown::of`] the list as [`shows`] gives it.
    /// [`sites_fit`]: every `span` of an interface object's globals, moved to `origin`, must be a
    /// [`spelled`] reads the row that denotes a module, and whether a row is hidden, off the view. (We know no text in which a cached file that
    /// [`Stated::handles`]
    /// [`Stated::over_parts`]
    /// [`Stated::parsed_on`], with this build's own lines.
    /// [`Stated::parsed_shows`], to look entries up in.
    /// [`Stated::passes`]
    /// [`Stated::refused`]
    /// [`Stated::rests_on`]
    /// [`Stated::states_what_its_rows_lack`]
    /// [`Stated::unused`]
    /// [`Stated::walked`]
    /// [`Table::entered_since`] of a mark taken before the module's first declaration
    /// `[string, kind, [start, end], [[[start, end], kind of note, string], …]]`, `start ≤ end`, with `[k]` for a place that is a ticket), whether the
    /// `docs/tooling.md` ("A checked file as JSON") names each key. `file`: the whole file's bytes, whose header this is ([`Header::parse`]).
    /// `import` and `saw` lines has a file that this run wrote or found valid (`has_file`), as [`write`] asks. Then
    /// `items`, which stand by kind and by rising id.
    /// `lib`'s `X`, looked at `lib`'s `Y` too and reaches `Prim` and `lib`, with the given reads section
    /// `mod` lines as it stands when the file is read
    /// `module` was elaborated: it entered `rows`, and brought `own`. If it cannot be written, later runs elaborate it too.
    /// `module`, whose texts are `texts`, comes next, and is loaded if the file has it. `None`: it is to be elaborated.
    /// `None`: it has no interface line, or that does not parse
    /// `None`: it has no tactics, or the caller has entered them
    /// `None`: they have been put aside
    /// `Ok`: how many reads were asked, for the cache-debug line.
    /// `Ok`: how many reads were asked.
    /// `rank_of`: a module's number now. Where conversion meets two definitions of two modules it unfolds first the one
    /// `Some` if the members of its sets may be looked up later: a set's hash is then the one that the file shows. (A file in part may have two rows of one name, and shows one hash.)
    /// A `--@ notes` line's value read back: the shape is checked here (a list of
    /// A blob that is taken apart where it lies gives each read as the copy has it, and reads of one owner have one place.
    /// a child, by its whole name, and the library that is mounted there
    /// a declaration was rejected or left unadmitted (holes): the module's tables are not the
    /// A file holds only while the modules on its lines stand in the order of their recorded places.
    /// A file judged APART is asked every read that has an owner and no other, and the tables all
    /// A file of this format with no items, for the module `M` of library `lib`, which imports
    /// A hash table of places in `names`, each plus one; 0 is free. A name lies in one of its [`Shown::slots_for`]. Empty: the names are few, or too many have one hash, and they are searched by halves.
    /// a module was loaded, or refused
    /// a name, and whether the host gives the module a child of that name
    /// A part is of no text and states no table of its module's: the two keys are null, and do not hand on the word that stands in the file for "nothing".
    /// a path from the top, and what it means among the mounts ([`antt_text::show::Mounts::meant`])
    /// A read, owned by the module that its name begins with if that is one of `lib`'s.
    /// a run of some group stopped on a bug of antt's, and what it read is lost; a later run may go through, and write the file
    /// A source-only mark has no checksum, and is four lines: one that is cut anywhere, or has a line more or fewer, is refused.
    /// a variable's name, and whether the project lets a path begin with it
    /// a whole name, and the path by which the text writes it ([`antt_text::show::Mounts::written`])
    /// a whole name, and what a mount on its way makes of it ([`antt_text::show::Mounts::below_as_written`])
    /// a whole name, and whether a mount lies on it at some place of its library ([`antt_text::show::Mounts::cover`])
    /// All that [`Header::valid_for`] asks ahead of the reads.
    /// All that the module shows under `name`.
    /// among `imports` and then `saw`
    /// An entry that is not as its kind's entries are made is refused, and not given as it may be meant.
    /// an import of it, or another module that it looked at, was itself elaborated from source this session
    /// An older format's file is refused FOR ITS FORMAT — said on its first line — not for some
    /// and notes it stands and whichever way its segment is padded; a file that has none, or does
    /// And the ids from `from` up to `to`, without `to`. They lie above all that it has so far.
    /// and what a comparison costs. A number moves when an import is added or taken away beneath its module, or a
    /// another shape, a second line, and an artifact with no notes line are refused;
    /// Another source: refused.
    /// as [`Refused::NothingAdmitted`], but what stopped it is that taking in an item (the
    /// assertion in a build that has those on). The digest does not say whether they fit: it
    /// before anything was admitted — the session then records the module source-only under this
    /// body.
    /// budget and the arena's room are no reason (the module doc, VALIDITY).
    /// But for the rows that [`may_wait`], and the members that are [`is_for_later`].
    /// character or past the end names another place than the note's (and fails a debug
    /// checksum, and is checked for its four lines alone. `Err` says what is wrong. Whether a place fits the module's source is not asked: the source is not at hand.
    /// constructor's stable name has the FIRST type of its declaration, so one that moves from one type of a `mutual` block to another
    /// constructors of different types.)
    /// dependency of a library in the project file; no read sees that, and only the order of two numbers
    /// digest is looked at); a source-only mark's ends at the first other line or the end.
    /// direct imports by name, each with its line ([`SeenLine`]) as this session has it; `None` for an import
    /// does not write it.
    /// Each kind's entry has its own keys: what the name holds is told apart, and a hash is given only where there is one.
    /// each note as its place and its words: `noted`, spelled ([`Note::spelled`])
    /// each of its kernel items that is an axiom or rests on one, by the kernel's name, with the hash of those axioms
    /// each read that has an owner was held to what its owner's file shows, and the module was left UNOPENED: nothing of the
    /// elaborated over the rows — it is in error this run
    /// encoded (`antt_text::binary::NotEncodable`), or its written body was refused on a later LOAD
    /// Every id from `first` up (of definitions, of data declarations, of records) that `g` has issued.
    /// every read the module's groups made of OTHER modules' items, and a read of each row of another module that its scope check, or
    /// Every table that the module's scope check consumed hashes as recorded (`table_of`: a
    /// excludes it; the announced count is checked; incomplete decodes to None.
    /// extension the file names (the module doc, VALIDITY).
    /// file that is held to a hash has no read of a part's module asked: [`crate::carried`], THE RULE.)
    /// file's body was decoded or admitted (`crate::session::CheckOptions::session_wanted`)
    /// file's list as it was and give none
    /// finds none of the recorded reads reading differently now. It is handed all of them, or, if `apart`, those that have an
    /// first been left unopened
    /// first offset that does not fit; a reader treats the file as it treats a damaged one, and
    /// for [`Header::notes_fit`]: a reader treats a file that fails as a damaged one, and the writer
    /// for which the file has a handle.
    /// from [`write`]: what the module shows ([`shows`]), as the file lists it. [`refreshed`] and [`restated`] leave the
    /// From the head's bytes: the lines up to the `head` line, and nothing after it. It is held to all that
    /// gives the hash of a name that is free. So what was looked for and not found reads otherwise once it is there.
    /// group of declarations that went by two or more, least number first, each module by the place of its line
    /// has them, are this run's. A root above an edit also stands so, if nothing that it read has moved.
    /// head line: it is given whole, and parsed whole.
    /// How long the head is, and [`seal_of`] the file. `kept`: the head's bytes, or those lines alone.
    /// How many bytes of its file stand behind the items.
    /// How many bytes of its file the head is.
    /// how many kernel items the body held
    /// how many surface declarations it admitted ([`Stated::declarations`])
    /// how many surface declarations the module had admitted ([`Stated::declarations`])
    /// How much memory it takes.
    /// is kept turns on what is hidden, and have not shown that there is none: `Scoper::module_path` goes on to a shorter prefix where a
    /// It is what a printed text hangs on that may write an item behind such a row, `Q.AA.x`: a row that comes may give a way, or a shorter one, and a member
    /// it reached, and every module on its `import` and `saw` lines has a file that this run wrote or found valid
    /// it treats a damaged one.
    /// it, or why it gives nothing.
    /// it: [`Shown::says`].)
    /// Its data declarations that `g` holds, by rising id.
    /// its declarations that have notes, with them ([`Header::notes`])
    /// its declarations that have notes, with them ([`Header::notes`])
    /// Its definitions that `g` holds, by rising rank, and those of one rank by rising id. (An id that was spent on something refused or withdrawn holds nothing.)
    /// its fixity, as a cached file states one, or `-`
    /// Its kernel items that `g` holds: the definitions, then the data declarations, then the records.
    /// its library's name (empty in a session with no library)
    /// its plug-in, looked at (`crate::scope::Scoper::looked_at`), deduplicated ([`Stated::reads`]), or `None` when the session did not record them all
    /// Its records that `g` holds, by rising id.
    /// keeps it. And `use` lines look at the constructor's own type: two of their items may share a spelling only if they are
    /// kernel's scope pass) went over one of THIS run's limits
    /// key's walk ran out of stack, or a limit ended the look for an `open`'s fields: an artifact of it would not be what a run under a higher limit makes. The field names the limit, for
    /// later line this format shapes differently.
    /// Lets go of the long lines by which a file is judged. Whoever opens the module, or judges the file after all, parses it anew.
    /// Lets go of the names on the `saw` lines too, once the caller holds those modules by number.
    /// Lets go of the rows, which take more memory than the interface line, and are not asked for again until they enter.
    /// lie across an edge in some case. What it gives parses as the head that the whole file's header has.
    /// marks their rows as not admitted, as after [`Refused::PartWay`]. That does no harm there: a part has no text to elaborate over
    /// matters.
    /// module lacks the next segment. It is in the answer, so that the answer is all that the view says.)
    /// module's library, on the `mod` lines above the modules that it reaches, and on what imports what among those: no read sees any
    /// module's, and whether all its rows). `to_be_held` leaves out the table of a module of which the session has only a part
    /// more in another admission order (docs/tooling.md, admission order). It says which limit that was, where that is known.
    /// name is taken only if the module has its next segment, "even one hidden from this file".)
    /// name, whether the row is `pub` (a whole view has the private ones too), and the stable name of the item with members that shares its spelling, in the table's order.
    /// names, each with its line; `None` as for an import
    /// node lists kept from encoding the module's records; from the session that holds its items only
    /// not hold together, gives none.
    /// nothing asked of the session; or `None`: its reads were all recorded and all had owners, the module reaches what
    /// Nothing is given of a checked file that is not as it was written: it is checked against its `digest` line ([`Stated::intact`]), the list of what the module
    /// Of a file that was read whole, `bytes`, its head alone: the bytes that [`read_head`] gives, and what [`HeadAlone::parse`] makes of
    /// Of a part ([`crate::carried::load`]) some clusters may have come in by then. The caller has the kernel withdraw their items, and
    /// of a row of the whole table: what [`ModuleExports::outside`] would make of its `unfold`. (A module below may pass the row on.)
    /// Of a source-only mark, which has no head line.
    /// of an item that comes may cover one.
    /// of definitions, of data declarations and of records: none empty, each run above the one before it
    /// of each top-level group of the module that brought more than one kernel item: its items (`crate::by_need`)
    /// Of the entries `list`, in their order.
    /// Of the row that denotes a module, [`NameRow::passes`]. Under the empty spelling: that of each such row. Under [`WHAT_IT_TAKES`]: what the module takes. Under
    /// of the three.
    /// once `lines_gone` is set: the modules of the `saw` lines, each followed by a blank
    /// one has entries of several kinds.
    /// owner, which it holds to what their owners' files show (no edit of another module moves one that needs no owner,
    /// Panics if [`HeadAlone::its_turn_is_over`] has let go of the lines that the caller wants.
    /// places fit the module is [`Header::notes_fit`]'s to say.
    /// Put the maps back as they were before the inserts recorded here.
    /// qualifiers above their modules, each with the answer (`--@ written`, format 40; [`Header::written_as_before`])
    /// range `holds` accepts; a global with no span passes (it is entered at 0..0); the words name
    /// reaches is other than that run saw it (`crate::judged`). Of its file (a part has none) only the length and the seal were looked at; and the head, for a module above it that was judged. What the report says of the module's check is what the record says; a text and a path, where it
    /// read: every length of head round the first two blocks' edges is tried, so that the key, the line and its end each
    /// reason instead of re-writing the same bytes; also a caller's mistake the writer refuses
    /// record now.
    /// refused after its items were admitted (the interface line is unusable, or some of its rows
    /// refused with NOTHING admitted (a row for a held item, a body that did not decode, or an item
    /// run is under `--allow-holes` (the module doc, VALIDITY).
    /// run without `--allow-holes` goes no further into such a file ([`HOLED_FILE`]).
    /// run: a stale read refuses (naming it), all reads holding keeps, and a changed table of ANY module whose table
    /// says the file is as written, not that its writer was honest or right. `Err` names the
    /// second time, unless they were let go.
    /// shows against the content hash ([`Stated::parsed_shows`]), and the reads against their stated number ([`Stated::parsed_reads`]). A source-only mark has no
    /// signature or is an axiom. They are all the rows that a run has of a module which it takes from this file. `Err`: a reader treats the file as
    /// slicing the source there ([`crate::span::LineMap::line_col`]), which for an offset inside a
    /// source again ([`Stated::imports_written`])
    /// source-only marker, which has no such line (an artifact without it is refused by
    /// Takes what a job has parsed of [`HalfOpened::line_put_aside`]. `None`: it is parsed when it is asked for.
    /// that the kernel rejected): the module can be elaborated from source, over the same tables
    /// The `--@ notes` line's value for `noted`.
    /// The `--@` lines at the top of `bytes`: an artifact's header ends with its `--@ body N` line
    /// The `import` and `saw` lines.
    /// The `pub` rows, for a module that has no child: what its other `use` lines brought is not looked up.
    /// The build id is the contents of the `GNU` note of type 3, wherever among the note segments
    /// The build's stamp joins a hash of the sources with the executable's build id, and
    /// The checked file as one JSON object, for a program that does not link this crate: `antt print --json` prints it, and
    /// The declaration with the notes `noted`.
    /// The declarations among `decls` that have notes, as an artifact keeps them.
    /// The digest line leaves out the list of what the module shows. The content hash, which stands in the head, seals it.
    /// the dotted names of the text that were read as paths (`--@ paths`, format 36). Which modules they lead to is asked of the tree of
    /// the encoded bytes did not read back as the module's checked items
    /// the entries, in the list's order: each one's kind ([`crate::records::ReadKind::tag`]) and hash
    /// the entry that the file states last: the steps if they are not the run's, else the arena's room, if it is beyond the run's and the budget is not; else the bytes.
    /// The file of the cache directory `dir`. One that is damaged, or another build's, has nothing. `added`: what else goes into the keys.
    /// the file with the modules of this run, and whether one of them was elaborated
    /// The first questions of [`Header::valid_for`]. `Err`: another kernel, or another source.
    /// the global and the numbers as the file wrote them.
    /// the hash covers this crate and the workspace crates it depends on, as `build.rs` reads
    /// The hash that the module shows for a read of this kind and name. `None`: it shows none. (Of a spelling that means that the view says nothing of
    /// The head line seals every line that a run judges a file by: the interface line alone stands behind it, wherever the
    /// The header is taken apart with every field named and no `..`. So whoever gives the format a new line must say here what the object gives of
    /// the host gives the module some child
    /// The interface line, if what it says has been put aside.
    /// The items of [`Header::written`] that are written through another module, or as a mark, each with its way.
    /// the items of other modules of which the display asked how they are written where their whole names would stand, or paths down from
    /// The items that must enter before the rows.
    /// the kernel items the module added
    /// the limits that it was elaborated under ([`Stated::made_under`])
    /// The line's words after its key.
    /// The lines of a file that holds nothing, but for `more`.
    /// the lines that any reader of the file goes by
    /// The module STANDS AS JUDGED: this run did not visit it. It was a root of the check, a text over a file below or a part, or its plug-in lets it stand ([`crate::plugin::Plugin::stands_below`]); an earlier run took it from a valid checked file or made it from source and wrote one, and neither it nor anything that it
    /// the module was loaded: at its own turn, every read having been asked of the session; or later in the run, having
    /// The module was not admitted whole: a field may be refused, or share its name with a refused row, so its records enter at the opening.
    /// the module's declarations that have notes, with them (`--@ notes`, format 14); `None` for a
    /// the module's items admit no writable order (a cycle in their mention lists) or cannot be
    /// the module's name
    /// the module's source: what the notes' positions are positions in ([`Header::notes_fit`])
    /// The modules on those lines, which are kept when the lines are let go, until [`HeadAlone::forgets_what_it_saw`].
    /// The modules that are still to be opened, and in which a row can lie that the module's table names: a member of a set, or what a `use` line brought.
    /// The modules that its rows denote.
    /// The modules that the rows of this view of a file's table denote, by its `interface`.
    /// the modules to which a path of the text led and that could not be had, written as in [`Stated::imports_written`]
    /// the modules whose numbers the elaboration went by (`--@ stands`, format 27; [`Header::order_holds`]): a row for each
    /// The name at place `at` of `names`.
    /// the name of the module that brought a kernel item which is not this module's own; `None`: the build's own
    /// the names, end to end
    /// the names, in the list's order
    /// the native extensions whose module its source names ([`Stated::natives`])
    /// the notes as data, each with its kind, as [`crate::session::DeclReport::noted`] had them
    /// The notes line: what the writer's [`NotedDecl::line`] makes reads back as it was; a line of
    /// the numbers that its definitions get where the file is loaded ([`crate::session::numbered`])
    /// the other modules that its elaboration looked at ([`Header::saw`]), by name and in the order of the
    /// the other modules that the module's elaboration looked at
    /// The place of `name` in `names`.
    /// The reads blob round-trips (kinds, a con-shared pair, hashes, order); the items' body
    /// The reads section is complete, and `stale_read`
    /// the reports of its declarations that are axioms ([`Stated::axioms`])
    /// the reports of its declarations that stand in by their signatures ([`Stated::holes`])
    /// the reports of its declarations that were plainly skipped ([`Stated::skipped`]), a list
    /// The reports of the holes line and of the axioms line, by place, their positions held to `src`, the module's source (as
    /// The reports of the skipped line, by place, their positions held to `src`, the module's source. With [`Header::without_bodies`]'s they are all the rows that a run has of a module
    /// the row of that spelling that denotes a module: that module's name, and whether the row is `pub`
    /// The rows enter. (`items` is left at 0.)
    /// the rows of that spelling that denote globals, in the table's order: several where constructors share it
    /// the rows the module entered in the elaborator's table, in the order it entered them:
    /// the rows.
    /// the same. Whether it can be judged so: [`Header::asks_more`].
    /// The seal stands second, moves with each line and with the body, and is made anew with the file.
    /// the source-derived fact a later run's import graph needs without parsing this module's
    /// the stable (kernel) name of the global that it denotes
    /// The table has each kind of line once. (That it has every kind that [`Header::parse`] reads no test can show: a line that the parser does not know is refused there.)
    /// the view is a part's that lacks rows ([`crate::scope::LeftOut`]): it counts only where nothing is found
    /// the view leaves out a row of that spelling. (Whoever asks is told that it is private; and a path by a module's whole
    /// THE WHOLE OBJECT, of a file that has every kind of line, each with something to say: what each key gives is pinned here, key by key.
    /// the writer does not write it ([`write`]).
    /// them off the manifests: a new one changes this list, to be renewed knowingly.
    /// them. For a run that has done with the rest: the interface line, which is by far the longest, what was parsed of it, and the
    /// ticket for which the file has no handle.
    /// Under the EMPTY spelling, which no text can write: all the rows of the view that denote modules, each with its spelling, that module's
    /// valid_for's outcomes. A file that does not list its reads: refused. Else the tables and the reads are asked in every
    /// was consumed refuses before a read is looked at. An import with no file in this run, or another module that was looked at: refused.
    /// was gone through
    /// were entered): the caller has the kernel withdraw the items, but the module's source is not
    /// What [`Header::parse`] makes of the whole file `bytes`, which begins with the head that this was parsed from: the head's lines are not read a
    /// What `modules` has under `key`: all of it, the interface, and the items.
    /// What a [`crate::records::ReadKind::Named`] read records: [`crate::records::NAME_FREE`] where the view says nothing of the spelling, or [`crate::records::NAME_NOT_CARRIED`].
    /// What a view says of a spelling: each thing that it says moves the hash, the order of the rows too, and a view that says nothing
    /// What its `head` line seals.
    /// what kind of thing that global is, and where its module's name ends, which its stable name does not say; of a constructor, the constructor's own type too. (A
    /// what some group of the module elaborated to depended on how much was left before a limit that no file states,
    /// What the digest does not see, and the reader of the header lets through, is refused here: a row of `stands` that names no line, and a place that is a
    /// what the display took for a module's name while the module was checked, sorted
    /// what the header is warned of beside `unused` (`--@ warnings`, format 44)
    /// What the module's table says of a view and a spelling (`name`: [`named_read`]): what a [`crate::records::ReadKind::Named`] read of that table would
    /// what the name passes and what the module takes, as text; empty if both are nothing
    /// What was read, if it was held to this head.
    /// Where a run under `limits` does not use this artifact for its limits ([`Header::not_for`]): the limit that is the reason. It goes by
    /// where it ends in `text`: it begins where the name before it ends
    /// where it is written, if it is
    /// where its entries end in `entries`: they begin where those of the name before it end
    /// Where the head ends in `bytes`, the file or its head.
    /// Whether [`HeadAlone::its_turn_is_over`] has been called.
    /// whether [`HeadAlone::its_turn_is_over`] has emptied the lines by which the file is judged
    /// Whether [`Header::written_as_before`] has anything to ask.
    /// Whether `at` is a place of the module, whose source is `src`: a range of that on character boundaries ([`Span::holds_in`]), or a ticket
    /// Whether `file` begins with the head that this was parsed from. `kept`: that head's bytes, or [`seal_of`] them.
    /// Whether `g` holds the same items under its ids and under `other`'s.
    /// Whether a cached file's header states holes, read off its first lines without parsing it: a
    /// Whether a goal on its holes line was only counted.
    /// Whether each item of [`Header::written`] is still written as it was; `Err`: the first that is not. `now`: how it is written now
    /// Whether each line that serves a run under `limits` says `alone`.
    /// Whether every declaration site of the interface line is a place of the module, whose source is `src`
    /// Whether every span of the notes line, of the unused, warnings and tactics lines is a place of the module, whose source is `src`
    /// Whether one of [`Stated::row_spellings`] is `such`. The interface line is long, so the list of what the module shows is asked first: it has every spelling of the whole table.
    /// whether some read of the module's was found to be nobody's, or its reads were not all recorded
    /// whether that global has members written after a dot
    /// Whether the definitions `names` (with a space between), all of the module, stand in that order in it: what a
    /// Whether the file tells of a declaration with holes.
    /// Whether the file's reads were all recorded and all had owners: the first two of what [`Header::asks_more`] asks.
    /// Whether the module was left unopened: nothing of its items was decoded, and nothing admitted.
    /// Whether the modules whose numbers the elaboration went by still stand as they stood ([`Header::stands`]).
    /// Whether the project answers each [`AskedOutside::Begins`] as it did; `Err`: the first that it does not.
    /// Whether the reads can be read, and each name of which the module asked whether it is a module's has the answer that `named` gives. These reads alone go by [`Header::reaches`].
    /// Whether this artifact may stand for the module now. Same kernel, same source ([`Header::is_of`]); each module on its
    /// Whether this view of the module's table has a row that denotes a module ([`Spelled::passed_on`]).
    /// which it takes from this file. `Err`: a reader treats the file as it treats a damaged one.
    /// Which of so many `slots` may have the place of `name`, in the order in which they are tried. At most 64 are: a text can choose names with one hash.
    /// whoever is told that the module has no file
    /// whole module
    /// whose module has the greater number, and that can decide what an implicit argument is solved to
    /// Why a run does not use this artifact on account of its holes, or `None`: it has none, or the
    /// Why a run under `limits` does not use this artifact, or `None` if the step limit, the byte
    /// Why a run with the extensions `enabled` does not use this artifact, or `None` if it has every
    /// Why the file cannot be judged APART, that is, by the cached files of the modules that it looked at and with
    /// with no artifact this session — then no artifact is
    /// with nothing refused (`crate::incr::Recorder::limit_felt`), or some group had no key because the
    /// writer had it, and [`Header::parse`] takes no other line there.
    /// Writes the file anew, if a module was elaborated. A failure costs later runs their time, and nothing else.
    /// written (its line could not be honored by a reader)
    4 * module_of_row(table, g, name).len() + kind
    ] {
    ahead: &[GlobalId],
    antt_terms::trust::TrustedAdmission::granted_by_the_user()
    antt_text::binary::Source<'_>,
    antt_text::show::first_name(module) == crate::session::PRIM_MODULE_NAME
    arena.unwrap_or(antt_terms::syntax::ArenaCapacity::LARGE)
    arena: Option<antt_terms::syntax::ArenaCapacity>,
    ARunStopped(String),
    as_the_file_states, has_its_sum, head_of, seal_of, sealed, written,
    AtLimit(String, Option<crate::elab::error::Limit>),
    before: usize,
    before: usize,
    Begins(String, bool),
    Below(String, Option<String>),
    binder_row(b).json()
    body.extend_from_slice(&directory_blob);
    body.extend_from_slice(&shows_blob);
    body: &mut antt_text::binary::Opened,
    build_id_of(&mut exe).ok_or_else(|| {
    build_stamp().1.as_deref()
    build_stamp().1.is_none()
    bytes: &[u8],
    bytes: &[u8],
    called: &str,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    const EXP: &str = "sha256:2222222222222222222222222222222222222222222222222222222222222222";
    const NT_GNU_BUILD_ID: usize = 3;
    const OWN: &str = "sha256:5555555555555555555555555555555555555555555555555555555555555555";
    content: &str,
    Covered(String, bool),
    crate::ast::Fixity { assoc, level }
    crate::incr::reuse::decode_skipped_over(&crate::records::ReportJson(listed), src, tickets)
    d: antt_terms::syntax::DefId,
    datas: &[DataId],
    debug_assert_eq!(first, scope_globals.len(), "the two tables run in step");
    declared: &mut std::collections::VecDeque<crate::elab::Unfilled>,
    e: antt_text::FrontError,
    entries: Vec<(u8, antt_text::hash::Digest)>,
    entries_end: usize,
    entry_of(rows::Declared::of_json(gv)?, file, origin, gid)
    exports: &ModuleExports,
    exports: Option<&ModuleExports>,
    FeltTheLimit(crate::elab::error::Limit),
    file.read_exact(&mut head).ok()?;
    file.read_exact(&mut table).ok()?;
    file.seek(SeekFrom::Start(0)).ok()?;
    file.seek(SeekFrom::Start(table_at)).ok()?;
    file: FileId,
    file: FileId,
    file: FileId,
    file: FileId,
    file: FileId,
    file: FileId,
    file: FileId,
    first: usize,
    fixity_row(f).json()
    fn a_blob_taken_apart_gives_the_reads_that_a_copy_has() {
    fn a_build_id_is_read_from_a_note_and_from_nothing_else() {
    fn a_mark_that_is_not_whole_is_refused() {
    fn a_module_row_and_a_hidden_row_are_read_off_the_view() {
    fn a_part_has_no_source_and_no_tables() {
    fn an_entry_is_taken_apart_by_its_kind() {
    fn an_entry_that_is_not_of_its_kinds_form_is_refused() {
    fn an_entry_that_is_shown_is_found_by_its_kind_and_name() {
    fn an_older_format_is_refused_by_its_version_line() {
    fn at_its_turn(&self) -> &Header {
    fn begins(&self) -> impl Iterator<Item = (&String, bool)> {
    fn by_hash(&self) -> Option<Vec<u32>> {
    fn declaration_sites_are_held_against_the_text() {
    fn default() -> ItemEncoder {
    fn deref(&self) -> &Stated {
    fn deref_mut(&mut self) -> &mut Stated {
    fn drop(&mut self) {
    fn each_thing_that_a_view_says_of_a_spelling_moves_its_hash() {
    fn file(reads: Option<&[OwnedRead]>) -> Vec<u8> {
    fn file_with(more: &str, items: &[u8]) -> Vec<u8> {
    fn first_line() -> String {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn hash_into(&self, h: &mut antt_text::hash::Sha256) {
    fn hashes_of_sets(&self, loader: &crate::by_need::Loader) -> Option<std::sync::Arc<Shown>> {
    fn is_a_place(&self, src: &str, at: Span) -> bool {
    fn is_of(&self, source_hash: &str) -> Result<(), String> {
    fn json(&self) -> Value {
    fn judged_apart_a_file_is_asked_the_reads_that_have_an_owner() {
    fn kind_of(table: &Table, g: &Globals, global: GlobalId) -> String {
    fn lacks(&self) -> Option<&'static str> {
    fn line(noted: &[NotedDecl]) -> String {
    fn name(&self, at: usize) -> &[u8] {
    fn of(
    fn of(
    fn of(header: &Header) -> Option<InterfaceRead> {
    fn parse(val: &str) -> Option<AskedOutside> {
    fn parse_as(bytes: &[u8], head_alone: bool) -> Result<Header, String> {
    fn parsed_on(
    fn place_of(&self, name: &[u8]) -> Option<usize> {
    fn rd(kind: ReadKind, name: &str) -> OwnedRead {
    fn read(kind: ReadKind, name: &str, hash: Digest) -> Read {
    fn reads_hold(
    fn seen(&self) -> impl Iterator<Item = &SeenLine> {
    fn slots_for(name: &[u8], slots: usize) -> impl Iterator<Item = usize> {
    fn tables_hold(
    fn take(&mut self, gl: &Global) -> Result<(), String> {
    fn take(&mut self, key: &str, val: &str, line: &str) -> Result<(), String> {
    fn the_build_stamp_names_sources_and_executable() {
    fn the_format_that_a_file_states() {
    fn the_head_is_read_alone_wherever_it_ends() {
    fn the_head_line_seals_all_but_the_interface_line() {
    fn the_kernel_line_is_taken_apart_as_it_was_put_together() {
    fn the_list_of_what_is_shown_is_sealed_by_the_content_hash() {
    fn the_notes_line_reads_back_and_a_bad_one_is_refused() {
    fn the_order_of_the_modules_on_the_lines_is_held() {
    fn the_reads_blob_round_trips_and_is_counted() {
    fn the_seal_tells_one_file_from_another() {
    fn the_table_of_lines_has_each_kind_once() {
    fn the_whole_object_of_a_file_with_every_kind_of_line() {
    fn under<'b>(mut modules: &'b [u8], key: &str) -> Option<[&'b [u8]; 3]> {
    fn validity_by_the_tables_and_the_reads() {
    fn what_does_not_hold_together_is_refused() {
    fn words(&self) -> String {
    for &row in rows.iter().take_while(|_| in_part) {
    for (_, sd) in derived() {
    for (at, (declared_as, stated)) in globals.into_iter().enumerate() {
    for (c, d) in &sd.ap {
    for (c, helpers) in &sd.tails {
    for (d, entry) in reports.iter_mut().zip(entries) {
    for (e, _, i) in &own {
    for (entry, axiom) in entries.iter_mut().zip(axioms) {
    for (g, gv) in ahead.iter().zip(rows) {
    for (i, &gid) in members.iter().enumerate() {
    for (id, d) in own.defs(g) {
    for (name, hash) in m.items_resting {
    for (place, (id, d)) in defs.enumerate() {
    for (row, may_wait) in iface.uses?.into_iter().zip(may_wait) {
    for (written, module) in reach {
    for block in iface.blocks? {
    for crate::scope::ModuleRow {
    for d in items.iter().filter_map(|it| match it {
    for d in m.own.datas(g) {
    for d in own.datas(g) {
    for gv in globals {
    for imp in &exports.names {
    for line in text.lines() {
    for ph in table.chunks_exact(entry) {
    for r in m.own.records(g) {
    for r in own.records(g) {
    for row in iface.derived? {
    for row in iface.exports? {
    for row in iface.modules? {
    for row in rows {
    for spelling in brought.chain(exported).chain(others).take_while(|_| any) {
    for syntax in &exports.syntax {
    for trio in [
    for view in [m.exports, &m.exports.outside()] {
    format!(
    format!("--@ notes {}\n", NotedDecl::line(noted))
    format!("module {module}, which this module looked at, has no usable cached file in this run")
    format!("sha256:{}", h.finish().to_hex())
    FORMAT, LINE_KEYS, SOURCE_ONLY_MARK, content_hash, digest_of, resealed, sha256, stated_format,
    from + (a[from..].iter().zip(&b[from..]))
    FromOutside,
    g.lookup(name).is_some() || g.lookup_data(name).is_some()
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: Installed<'_>,
    gid: &dyn Fn(usize) -> Result<GlobalId, String>,
    gid: &dyn Fn(usize) -> Result<GlobalId, String>,
    Given(String, bool),
    gl: &Global,
    globals: &Globals,
    globals: &mut Globals,
    globals: &mut Globals,
    globals: Globals,
    gv: &Value,
    h.bytes(b"antt-exports-shallow-4");
    h.bytes(exports.identity.as_bytes());
    h.u64(exports.syntax.len() as u64);
    h.u64(modules.len() as u64);
    h.u64(names.len() as u64);
    h.u64(reach.len() as u64);
    h.u64(u64::from(*takes));
    h: &mut antt_text::hash::Sha256,
    had: Vec<u8>,
    has: (Vec<u8>, bool),
    hash_exported_names(&mut h, table, g, t);
    hash_supplied(&mut h, t);
    head: Head<'_>,
    head_of(std::fs::File::open(path)?)
    header
    header.notes_fit(m.src).map_err(NotWritten::NotReadBack)?;
    header.sites_fit(m.src).map_err(NotWritten::NotReadBack)?;
    header: &Header,
    header: std::borrow::Cow<'h, Header>,
    held.sort();
    holds: &dyn Fn(Span) -> bool,
    holed: Option<&[String]>,
    holed: Option<&[String]>,
    if !(56..=256).contains(&entry) {
    if !at_body {
    if !at_body {
    if !came.is_empty() {
    if (&header.written, &header.passes, &header.asked[..]) != (&m.written, &m.passes, m.asked) {
    if (nothing_came || no_body) && at_a_limit {
    if count < ahead.len() {
    if declared.name != row.name {
    if head[..6] != *b"\x7fELF\x02\x01" {
    if header.interface_line.as_deref().map(<[u8]>::trim_ascii_end)
    if header.kernel_items(&bytes) != &body[..items_bytes]
    if header.notes.as_deref() != Some(&m.notes[..]) {
    if header.parsed_shows(&bytes).as_ref() != Ok(&shows) {
    if header.part.is_some() {
    if i >= count {
    if item != Some(name) || !scoped || !row.set.is_empty() {
    if let Err(e) = outcome {
    if let Err(why) = header.states_what_its_rows_lack() {
    if let Some((module, _)) = lines.find(|it| it.1.is_none()) {
    if let Some(blob) = reads_blob {
    if let Some(d) = reports.iter().find(|d| !is_one(d)) {
    if let Some(d) = sd.discrete {
    if let Some(held) = held {
    if let Some(kept) = crate::session::KeptRefusals::read(line) {
    if let Some(shelf) = table.common.shelf(g) {
    if let Some(stray) = item_names(g, &items).find(|n| !n.starts_with(&own_prefix)) {
    if lists {
    if rows.len() < ahead.len() {
    if scope_name != scoped_as {
    if silent && !listed(&head.0.holes) && resting.is_empty() {
    if spelling == ALL_OF_A_BLOCK {
    if stated != held {
    if table.keeps_loaded_signatures {
    iface: &Value,
    iface: &Value,
    iface: impl Into<rows::Rows>,
    ImplicitBinder { name, instance }
    ImportFromSource(String),
    in_part: bool,
    in_part: bool,
    index: &mut crate::incr::NameIndex,
    index: &mut crate::incr::NameIndex,
    index: &mut crate::incr::NameIndex,
    index: crate::incr::NameIndex,
    interface: Option<InterfaceRead>,
    interface_of(
    is_one: fn(&crate::session::DeclReport) -> bool,
    item_name(g, ItemRef::Data(x))
    items
    items.sort_by_key(|it| name_among(g, *it));
    items: &[u8],
    items: &[u8],
    items: Result<crate::by_need::Apart, String>,
    items: Vec<String>,
    k: usize,
    k: usize,
    keep_the_signatures(&session, table);
    key: String,
    lacks: Result<(), String>,
    late: crate::by_need::Late,
    let (_, whole) = std::str::from_utf8(tables?).ok()?.split_once(' ')?;
    let (block, spelling) = match rows::at_the_blank(spelling) {
    let (block, spelling) = match rows::at_the_blank(spelling) {
    let (directory_blob, items_bytes) = (directory.encode(), body.len());
    let (format, version, stamp) = (parts.next()?, parts.next()?, parts.next()?);
    let (from_outside, by_need) = (seen == Some(Seen::FromOutside), seen.is_some());
    let (globals, lists) = (iface.globals?, iface.names_rows);
    let (hashes, held) = (
    let (imports, saw) = (held(&m.imports)?, held(&m.saw)?);
    let (kernel, content) = (kernel_id(), format!("in-name-only-{source}"));
    let (mut lists, mut tables, mut pos) = (Lists::default(), None, 0);
    let (mut row, prefix) = (it.clone(), format!("{module}."));
    let (mut t, mut at) = (exports, 0);
    let (name, instance) = (b.name.clone(), b.instance);
    let (own, used): (Vec<_>, Vec<_>) = (tables())
    let (seen, shown) = by_need.unzip();
    let (shows, shows_blob, [whole_table, content]) = content_of(g, table, &showing);
    let (src, rest) = stamp.strip_prefix("src-")?.split_once('.')?;
    let (table_at, entry, entries) = (
    let (whole, own) = match (row(g).kernel, row(g).kind, name.split_once(' ')) {
    let _ = header.interface.set(Some(interface));
    let a_field = matches!(gl.kind, GlobalKind::Field { .. });
    let absent = |what: &str| {
    let ahead: Vec<GlobalId> = declared.iter().map(crate::elab::Unfilled::id).collect();
    let all = rows::Interface {
    let among: Set<ItemRef> = nodes.iter().map(|n| n.0).collect();
    let antt_terms::store::Limits {
    let antt_terms::syntax::ArenaCapacity {
    let apart = |spelling: String| match rows::at_the_blank(&spelling) {
    let assoc = match f.assoc {
    let assoc = match f.assoc {
    let at_a_limit = matches!(
    let at_least = |(p, least): &(LevelParam, Level)| {
    let before = (loader.brought, loader.nodes);
    let before = session.items().len();
    let before = session.items().len();
    let before = session.items().len();
    let begins =
    let block = |(e, _): (&ModuleExports, _)| {
    let block = |[module, levels, parameters]: [u32; 3]| {
    let blocks = || {
    let body = (m.encode.0)(m.lists, source, &items, &data_sig).map_err(|e| match e {
    let body = header.kernel_items(bytes);
    let bodyless: Vec<String> = rows.iter().map(|d| d.name.clone()).collect();
    let bound = |it: rows::AtLeast| {
    let brought = (rows.uses.iter().flatten().zip(may_wait(rows, some_wait)))
    let brought = list("uses").filter_map(|row| {
    let brought = uses.clone().filter_map(|row| match row {
    let brought = |&(e, seen, i): &(&ModuleExports, bool, &Import)| rows::Use {
    let by_a_line =
    let bytes = encode_reads(
    let bytes = sealed(&stated.lines(&own), &body);
    let came = loaded_since(session, before);
    let came = match (row.kind, g.lookup_data(&whole)) {
    let con = |c: u32| -> Result<&str, String> {
    let content = content_hash(&whole_table, &bytes);
    let count = globals.len();
    let damaged = || {
    let data_named = |n: &str| -> Result<DataId, String> {
    let data_sig = |x| table.data_sig(x).cloned();
    let datas: std::collections::BTreeSet<u32> = datas.iter().map(|d| d.0).collect();
    let datas: Vec<DataId> = m.own.datas(g).map(|d| d.id).collect();
    let decl = (g.data(sd.sort.data))
    let def_named = |n: &str| -> Result<DefId, String> {
    let defs = m.own.defs(g);
    let derived = derived().map(|((d, _), sd)| {
    let derived = || (datas.iter()).flat_map(|&d| table.derived_for_data(d));
    let determined = |how: How| match how {
    let directory = crate::by_need::directory_of(&crate::by_need::Making {
    let dotted = |it: &Value| it.as_str().map(|it| it.replace(' ', "."));
    let earlier = |o| table.filled(o).cloned();
    let entries = line
    let entries = line.0.as_array().into_iter().flatten();
    let entry = row_entry(gv, file, Default::default(), &gid)?;
    let export = |&(e, seen, i): &(&ModuleExports, bool, &Import)| rows::Export {
    let exported = rows
    let exports = made((String::new(), iface.takes, Vec::new()), &blocks)?.with_blocks(blocks);
    let first = sd.sort.sort == 0 && decl.sorts.len() > 1;
    let first = table.len();
    let from = 8 * words.count();
    let from = length.checked_sub(lists.shows.checked_add(lists.reads)? as u64)?;
    let full = format!("{prefix}{}", gl.name);
    let gid = |at| row_id(at, count, &[], first);
    let gid = |at| row_id(at, count, &ahead, first);
    let gid = |at| row_id(at, rows.len(), ahead, first);
    let globals =
    let globals = rows.globals.iter().flatten().flat_map(|it| &it.1);
    let globals = session.into_globals();
    let half = HalfOpened::of(
    let half = HalfOpened::of(whole, it, (globals, table), holed, (loader, loading))?;
    let header = Header::parse(&bytes)
    let held = (header.interface()).and_then(|i| stands_for_a_held_item(i, &globals));
    let held = |lines: &[(String, Option<SeenLine>)]| {
    let how = |it| match it {
    let iface = iface.into();
    let in_part = skipped || !m.refused.is_empty();
    let index: crate::hash::Map<GlobalId, usize> =
    let interface = interface(g, table, scope_globals, m)?;
    let interface_line = serde_json::to_string(&interface).expect("a value can be written");
    let it = (k, module, rank, file, seen);
    let item = match (entry.kind, &row.stands_for) {
    let item = |row: &Value, name: &str| json!({"spelling": dotted(&row["spelling"]), "name": name, "pub": row["pub"], "module": false});
    let items = module_items(g, m.own, &|d| table.out_of_turn(d))?;
    let items = session.items().len();
    let kind = match kind {
    let kind = match row["kind"].as_str()? {
    let kind = match table.common.shelf(g).is_none().then(row) {
    let lent = |l: &crate::elab::Listed| rows::Lent {
    let level = f.level;
    let level = f.level;
    let line = |row| table.whether_it_waits_or_not(GlobalId(row)).kernel;
    let list = piece(from, lists.shows)?;
    let list = |key: &str| interface[key].as_array().into_iter().flatten();
    let listed = crate::records::ReportJson(listed);
    let listed = serde_json::from_str(line).map_err(|e| format!("bad axioms line: {e}"))?;
    let listed = serde_json::from_str(line).map_err(|e| format!("bad holes line: {e}"))?;
    let listed = serde_json::from_str(line).map_err(|e| format!("bad skipped line: {e}"))?;
    let listed = |it: rows::Lent| crate::elab::Listed {
    let listed = |list: &Option<crate::records::ReportJson>| {
    let loaded = half.with_its_rows(globals, table, scope_globals, index, table_of, loader)?;
    let loading = late.loading.of_the_source(header.head().source());
    let local = |gid: GlobalId| -> usize {
    let looked_up = |row: &&rows::Use| seen == Seen::Whole || row.public;
    let may_wait = may_wait(&iface, some_wait);
    let member = |e: &crate::elab::SetEntry| rows::Member {
    let members = (globals.flat_map(|row| &row.set))
    let mentions = |it: ItemRef| match it {
    let module = |(e, seen, m): (_, bool, &crate::scope::ModuleRow)| rows::Module {
    let ModuleExports {
    let modules = list("modules")
    let modules = || tables().flat_map(|(e, seen)| e.modules.iter().map(move |m| (e, seen, m)));
    let mut all: std::collections::BTreeMap<String, Rows> = Default::default();
    let mut at_body = false;
    let mut at_body = false;
    let mut below = None;
    let mut blocks: Vec<[std::sync::Arc<ModuleExports>; 2]> = Vec::new();
    let mut body = body;
    let mut exe = std::fs::File::open("/proc/self/exe").map_err(|e| {
    let mut globals = Vec::new();
    let mut h = antt_text::hash::Sha256::new();
    let mut head = [0u8; 64];
    let mut held: crate::hash::Set<&str> = Default::default();
    let mut held: Vec<String> = (items.iter())
    let mut kinds = crate::hash::Map::new();
    let mut late: crate::hash::TextMap<String, Vec<crate::scope::Unseen>> = Default::default();
    let mut line = crate::incr::reuse::encode_reports(axioms, Default::default());
    let mut made = |(path, takes, left_out): rows::Block, blocks: &[[std::sync::Arc<_>; 2]]| {
    let mut met: crate::hash::TextMap<&str, bool> = Default::default();
    let mut met: Vec<(&ModuleExports, bool)> = Vec::new();
    let mut nodes: Vec<(ItemRef, (u32, u32), Vec<ItemRef>)> = Vec::new();
    let mut o = json!({"kind": r.kind.word()});
    let mut one_each = OneRowEach::default();
    let mut one_each = OneRowEach::default();
    let mut out = format!(
    let mut out = String::new();
    let mut out = String::new();
    let mut out: Vec<ItemRef> = Vec::with_capacity(nodes.len());
    let mut own = None;
    let mut own = None;
    let mut own_rows: crate::hash::Map<std::sync::Arc<str>, GlobalId> = Default::default();
    let mut p = 0;
    let mut parts = line.strip_prefix("antt-checked-")?.splitn(3, '/');
    let mut placed: Set<ItemRef> = Set::new();
    let mut pos = 0;
    let mut pos = 0;
    let mut reach = exports.reach.sets();
    let mut reports = crate::incr::reuse::decode_reports_over(line, src, tickets)
    let mut rows = m.rows.to_vec();
    let mut rows = on_the_line(
    let mut said = [const { String::new() }; SAID];
    let mut scoped_as = gl.name.as_str();
    let mut session = antt_text::Session::on_globals(globals)
    let mut show = |kind: ReadKind, name: std::sync::Arc<str>, hash| {
    let mut shown: std::collections::BTreeMap<(std::sync::Arc<str>, u8), Read> = Default::default();
    let mut stands: Vec<Vec<usize>> = (m.stands.iter())
    let mut stated = false;
    let mut stated: Vec<String> = (stated.iter())
    let mut table = vec![0u8; entry * entries];
    let mut waited_for: Set<String> = Set::new();
    let name = &row.name;
    let name = crate::names::shown(&declared.name);
    let named = half.late_modules_named(table, loader);
    let named = |d: DefId, suffix: String| -> Result<(), String> {
    let named = |what: &str, kernel: &str| -> Result<(), String> {
    let no_body = e.limit == Some(antt_terms::store::Resource::Body);
    let none = |list: &str| list == "[]" || list.is_empty();
    let one = (spelling != ALL_OF_A_BLOCK).then_some(spelling);
    let one = |v: &Value| {
    let other = |table: &Table, name: &str| {
    let others = rows
    let outcome = session.load_items_trusted(items, &format!("{module}."), cache_grant());
    let outcome = session.load_items_trusted(items, &format!("{module}."), cache_grant());
    let outcome = session.load_some_items_trusted(body, which, after, &under, cache_grant());
    let outcome = take_on_trust(&mut session, body, module, table);
    let outside = shallow_exports_hash(table, g, &m.exports.outside());
    let own = list("exports").filter_map(|row| {
    let own = |it: &ItemRef| among.contains(it);
    let own = |key: &str| match key {
    let own = |n: &str| -> Result<(), String> {
    let own_prefix = format!("{}.", m.name);
    let pad = |n: usize| n.checked_next_multiple_of(to);
    let passes = gl.set.iter().any(|e| !e.passes.is_empty());
    let passes = |i: &Import| (!i.passes.is_empty()).then(|| table.passes_said(g, &i.passes));
    let paths: Vec<String> = (m.paths.iter())
    let place = |module: &String| {
    let places: crate::hash::Map<&str, usize> = (m
    let prefix = format!("{module}.");
    let prefix = format!("{module}.");
    let prefix = format!("{module}.");
    let prefix = whole.strip_suffix(&*row(own).name);
    let reach: std::collections::BTreeSet<_> = (reach.names())
    let read = body.body_of(globals, k, &format!("{module}."));
    let read = loader.ahead.as_ref().and_then(|it| it.take(&k)?);
    let read = read.filter(|it| it.2 == late.head);
    let read = read.map_err(|e| e.to_string())?;
    let read = read.map_or_else(|| late.file().read(), Ok);
    let read = |text| crate::ast::Passes::of_text(text, &|name| Some(row(name)?.0));
    let ReadLate(header, rest, ..) = read.map_err(|why| (k, Refused::NothingAdmitted(why)))?;
    let reads = match (&m.reads, &reads_blob) {
    let reads_blob = m.reads.as_deref().map(encode_reads);
    let record_named = |n: &str| -> Result<RecordId, String> {
    let refused = passes
    let refused = |why: String| {
    let row =
    let row = global_of(row, (entry.kind, entry.site), waits, &prefix)?;
    let row = |g| table.whether_it_waits_or_not(g);
    let row = || table.whether_it_waits_or_not(g).kernel;
    let row_named = |name: &str| (own_rows.get(name).copied()).or_else(|| other(table, name));
    let rows = (iface.get("globals").and_then(Value::as_array)).ok_or("missing globals")?;
    let rows = header.head().without_bodies(src).unwrap_or_default();
    let rows = Some((&mut *scope_globals, &mut *index, opened_late));
    let rows: Vec<GlobalId> = (m.rows.iter().copied())
    let scoped = matches!(entry.kind, GlobalKind::Field { .. }) || entry.name == *name;
    let showing = Showing {
    let shows = shows(g, table, m);
    let silent = head.notes().is_some_and(<[_]>::is_empty)
    let silent = said[0] == "[]"
    let site = Site { file, span };
    let skipped = m.skipped.0.as_array().is_some_and(|all| !all.is_empty());
    let some = |it: &&crate::records::ReportJson| it.0.as_array().is_some_and(|it| !it.is_empty());
    let Some(iface) = header.interface() else {
    let sort = &*(decl.sorts.get(sd.sort.sort as usize))
    let source = antt_text::binary::Source::of(g);
    let span = moved(site, origin)?;
    let src = late.src.as_deref().unwrap_or_default();
    let stands = crate::incr::reuse::is_of_the_holes_line;
    let stated = header
    let stated = Stated {
    let t = block.as_deref().unwrap_or(t);
    let tables = || (exports.iter().map(|e| (*e, true))).chain(blocks());
    let taken_at = (modules().filter(|it| !it.2.table.taken_at.is_empty())).map(|(e, _, m)| {
    let takes_something = spelling == WHAT_IT_TAKES && t.takes_in_all() != (0, 0);
    let text = std::str::from_utf8(bytes).ok()?;
    let text = |v: &Value| v.as_str().map(str::to_string);
    let u16_at =
    let u32_at =
    let u32_at =
    let u64_at =
    let under = format!("{module}.");
    let unfit = |why: String| {
    let uses = rows.uses.iter().flatten();
    let v: Value = serde_json::from_str(val).ok()?;
    let waits = (KernelRef::Waiting(id as u32), Default::default());
    let waits = |row @ rows::Use { spelling, of, .. }: &rows::Use| {
    let warnings: Vec<Value> = (m.warnings.iter())
    let whole = (rest, std::borrow::Cow::Borrowed(header));
    let whole = format!("{prefix}{}", row.name);
    let whole_table = shallow_exports_hash(table, g, m.exports);
    let with_tactics = late.with_tactics;
    let words = (a.as_chunks::<8>().0.iter().zip(b.as_chunks::<8>().0)).take_while(|(a, b)| a == b);
    let wrong =
    line
    line.0.sort_all_objects();
    line: &crate::records::ReportJson,
    line: &str,
    line: &str,
    line: &str,
    Loaded { reads: usize },
    loader.at_openings.0 += loader.brought - before.0;
    loader.at_openings.1 += loader.nodes - before.1;
    loader.enter_and_open(globals, table, (half.at_opening(table), named), rows)?;
    loader: &mut crate::by_need::Loader,
    loop {
    loop {
    m: &ModuleSlice<'_>,
    m: &ModuleSlice<'_>,
    m: &Showing<'_>,
    made_under.iter().for_each(|it| out += &it.line());
    made_under: &[MadeUnder],
    MadeUnder {
    match (gl.kind, gl.kernel) {
    match (sd.belows, first && sd.rec.is_some()) {
    match (sd.is_set, sd.no_confusion) {
    match *k {
    match by_a_line || !a_field && spelling == gl.name {
    match enter_tables(
    match holed {
    match it {
    match of.takes_in_all() {
    match r.kind {
    match r.kind {
    match t.block_path() {
    match t.block_path() {
    match table.common.shelf(m) {
    match way {
    Means(String, Option<String>),
    members: &[GlobalId],
    met
    module: &str,
    module: &str,
    module: &str,
    module: &str,
    module: &str,
    module: &str,
    module: &str,
    module: String,
    Mounted(String, String),
    moved(rows::site(gv)?, origin)
    mut items: Vec<ItemRef>,
    mut lines: impl Iterator<Item = &'a (String, Option<SeenLine>)>,
    mut nodes: Vec<(ItemRef, (u32, u32), Vec<ItemRef>)>,
    mut undo: Option<&mut Undo>,
    name_among(Installed::of(g), it)
    names: Vec<ShownName>,
    natives: &[String],
    nodes.sort_by_key(|n| n.1);
    None
    note_the_load(session, before, module, table);
    note_what_came(&came, module, session.globals(), table);
    nothing_came: bool,
    NothingAdmitted(String),
    NotReadBack(String),
    Object(iface).lines_named()
    Ok(())
    Ok(())
    Ok(())
    Ok((entry, row))
    Ok(all.json())
    Ok(Global {
    Ok(GlobalEntry { name, kind, site })
    Ok(HalfOpened {
    Ok(if from_outside {
    Ok(Loaded {
    Ok(match *k {
    Ok(match ahead.get(i) {
    Ok(o)
    Ok(out)
    Ok(reports)
    Ok(row.kernel)
    Ok(rows)
    Ok(rows::Fixity::of_json(v)?.map(fixity_of))
    Ok(rows::Global {
    Ok(Written {
    Ok(Written {
    on_the_line(
    opened_late: &mut crate::by_need::OpenedLate,
    ordered(
    ordered(nodes)
    origin: crate::span::Origin,
    origin: crate::span::Origin,
    origin: crate::span::Origin,
    origin: crate::span::Origin,
    origin: crate::span::Origin,
    origin: crate::span::Origin,
    otherwise(match e.definition {
    otherwise: impl FnOnce(String) -> Refused,
    out += "--@ exports - -\n--@ notes []\n--@ holes []\n--@ axioms []\n--@ rests-on []\n";
    out += &format!("--@ natives {}\n--@ reads incomplete\n", natives.join(" "));
    out_of_turn: &antt_text::session::OutOfTurn<'_>,
    outcome
    own.chain(brought).chain(modules).collect()
    own: &Own,
    PartWay(String),
    path: Option<std::path::PathBuf>,
    piece: impl FnOnce(u64, usize) -> Option<Vec<u8>>,
    prefix
    prefix: &str,
    prefix: &str,
    prefix: &str,
    pub asked: &'a [AskedOutside],
    pub asked: Vec<AskedOutside>,
    pub at: crate::session::ReadFrom,
    pub axioms: crate::records::ReportJson,
    pub axioms_under: &'a crate::hash::Map<ItemRef, Vec<antt_terms::syntax::DefId>>,
    pub beside_a_child: bool,
    pub bytes: Vec<u8>,
    pub content: String,
    pub declarations: usize,
    pub declarations: usize,
    pub denotes: String,
    pub derived: Vec<((u32, u32), Option<crate::elab::derived::SortDerived>)>,
    pub derived_for: Vec<(GlobalId, Option<Vec<crate::ast::Derived>>)>,
    pub encode: ItemEncoder,
    pub exports: &'a ModuleExports,
    pub exports: &'a ModuleExports,
    pub exports: ModuleExports,
    pub fields: Vec<((RecordId, u32), Option<GlobalId>)>,
    pub file: FileId,
    pub fixity: String,
    pub fn add(&mut self, from: [u32; 3], to: [u32; 3]) {
    pub fn asked(self) -> &'a [AskedOutside] {
    pub fn content(self) -> &'a str {
    pub fn datas<'g>(
    pub fn declarations(self) -> usize {
    pub fn defs<'g>(
    pub fn from_up(g: &Globals, first: [u32; 3]) -> Own {
    pub fn handles(self) -> &'a [crate::span::Handle] {
    pub fn hash(&self) -> antt_text::hash::Digest {
    pub fn hash_of(
    pub fn head(&self) -> Head<'_> {
    pub fn head(&self) -> Head<'_> {
    pub fn head_intact(self, bytes: &[u8]) -> Result<(), String> {
    pub fn imports(self) -> &'a [SeenLine] {
    pub fn imports_written(self) -> Option<&'a [String]> {
    pub fn in_part(self) -> bool {
    pub fn items(self) -> usize {
    pub fn json(&self, file: &[u8]) -> Result<Value, String> {
    pub fn kernel(self) -> &'a str {
    pub fn library(self) -> &'a str {
    pub fn made_under(self) -> &'a [MadeUnder] {
    pub fn module(self) -> &'a str {
    pub fn natives(self) -> Option<&'a [String]> {
    pub fn new(
    pub fn not_for(&self, limits: &antt_terms::store::Limits) -> Option<String> {
    pub fn not_for(self, limits: &antt_terms::store::Limits) -> Option<String> {
    pub fn not_had(self) -> &'a [String] {
    pub fn not_without(&self, enabled: antt_terms::native::NativeSet) -> Option<String> {
    pub fn not_without(self, enabled: antt_terms::native::NativeSet) -> Option<String> {
    pub fn not_without_holes(&self, allow_holes: bool) -> Option<String> {
    pub fn not_without_holes(self, allow_holes: bool) -> Option<String> {
    pub fn notes(self) -> Option<&'a [NotedDecl]> {
    pub fn notes_fit(&self, src: &str) -> Result<(), String> {
    pub fn notes_fit(self, src: &str) -> Result<(), String> {
    pub fn of(decls: &[crate::session::DeclReport]) -> Vec<NotedDecl> {
    pub fn of<'n>(list: impl IntoIterator<Item = ReadRef<'n>>) -> Shown {
    pub fn of_reads(list: &[crate::records::Read]) -> Shown {
    pub fn over_parts(self) -> bool {
    pub fn parse(bytes: &[u8]) -> Result<Header, String> {
    pub fn parse(head: &[u8]) -> Result<HeadAlone, String> {
    pub fn part(self) -> Option<u64> {
    pub fn paths(self) -> &'a [crate::scope::PathRead] {
    pub fn reaches(self) -> &'a [String] {
    pub fn records<'g>(
    pub fn refused(self) -> &'a [String] {
    pub fn rests_on(self) -> &'a [crate::session::RestedOn] {
    pub fn rollback(self, table: &mut Table, scope_globals: &mut GlobalTable) {
    pub fn same_items(&self, other: &Own, g: &Globals) -> bool {
    pub fn saw(self) -> &'a [SeenLine] {
    pub fn says(&self, name: &str) -> antt_text::hash::Digest {
    pub fn shown(&self, file: &[u8]) -> Result<Shown, String> {
    pub fn sites_fit(&self, src: &str) -> Result<(), String> {
    pub fn skipped_rows(&self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
    pub fn skipped_rows(self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
    pub fn source(self) -> &'a str {
    pub fn source_only(self) -> bool {
    pub fn stand(&self, names: &str) -> bool {
    pub fn states_holes(bytes: &[u8]) -> bool {
    pub fn tables(self) -> &'a [String; 2] {
    pub fn tactic_calls(self) -> Option<&'a [TacticCall]> {
    pub fn unopened(self) -> bool {
    pub fn unused(self) -> &'a [Span] {
    pub fn valid_for(
    pub fn walked(self) -> &'a [crate::scope::Walked] {
    pub fn wants_more_of(
    pub fn wants_more_of(
    pub fn warnings(self) -> &'a [crate::scope::HeaderWarning] {
    pub fn why(self) -> &'a str {
    pub fn without_bodies(&self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
    pub fn without_bodies(self, src: &str) -> Result<Vec<crate::session::DeclReport>, String> {
    pub groups: &'a [Vec<ItemRef>],
    pub handles: &'a [crate::span::Handle],
    pub hash: String,
    pub head: (usize, Box<[u8]>),
    pub hidden: bool,
    pub holes: crate::records::ReportJson,
    pub imports: Vec<(String, Option<SeenLine>)>,
    pub imports_written: &'a [String],
    pub items: usize,
    pub items_resting: &'a [(std::sync::Arc<str>, antt_text::hash::Digest)],
    pub items_resting: &'a [(std::sync::Arc<str>, antt_text::hash::Digest)],
    pub kind: crate::report::DeclKind,
    pub kind: String,
    pub lacks_rows: bool,
    pub library: &'a str,
    pub lists: &'a antt_text::binary::NodeLists,
    pub made_under: Vec<MadeUnder>,
    pub module: Option<(String, bool)>,
    pub module_of: &'a dyn Fn(ItemRef) -> Option<String>,
    pub name: &'a str,
    pub name: String,
    pub names: Vec<NameRow>,
    pub namespace: bool,
    pub natives: Vec<String>,
    pub not_had: &'a [String],
    pub not_had: Vec<String>,
    pub noted: Vec<Note>,
    pub notes: Option<Vec<NotedDecl>>,
    pub notes: Vec<(Span, String)>,
    pub notes: Vec<NotedDecl>,
    pub notes: Vec<NotedDecl>,
    pub numbering: antt_text::binary::Numbering,
    pub over_parts: bool,
    pub own: &'a Own,
    pub own: &'a Own,
    pub passed_on: Vec<(String, String, bool, Option<String>)>,
    pub passes: String,
    pub passes: Vec<Row>,
    pub paths: &'a [crate::scope::PathRead],
    pub paths: Vec<crate::scope::PathRead>,
    pub public: bool,
    pub reaches: Vec<String>,
    pub reaches: Vec<String>,
    pub reads: Option<Vec<OwnedRead>>,
    pub refused: Vec<String>,
    pub rests_on: &'a [crate::session::RestedOn],
    pub rows: &'a [GlobalId],
    pub rows: &'a [GlobalId],
    pub saw: Vec<(String, Option<SeenLine>)>,
    pub saw: Vec<SeenLine>,
    pub sealed: bool,
    pub shows: Option<std::sync::Arc<Shown>>,
    pub shows: Vec<crate::records::Read>,
    pub skipped: crate::records::ReportJson,
    pub source_hash: String,
    pub span: Span,
    pub src: &'a str,
    pub src: Option<std::sync::Arc<str>>,
    pub stands: Vec<Vec<String>>,
    pub stands: Vec<Vec<u32>>,
    pub stated: Stated,
    pub tactic_calls: Option<&'a [TacticCall]>,
    pub tactic_calls: Option<Vec<TacticCall>>,
    pub takes: Vec<String>,
    pub unfold: bool,
    pub unowned: bool,
    pub unowned: bool,
    pub unused: &'a [Span],
    pub walked: &'a [crate::scope::Walked],
    pub warnings: &'a [crate::scope::HeaderWarning],
    pub warnings: Vec<crate::scope::HeaderWarning>,
    pub was_used: bool,
    pub written: Vec<(String, Option<Spelling>)>,
    pub written: Vec<(String, Option<Spelling>)>,
    pub(crate) const FILE: &str = "records/built-in";
    pub(crate) fn a_row_for_a_module(&self, seen: Seen) -> bool {
    pub(crate) fn asks_how_items_are_written(self) -> bool {
    pub(crate) fn asks_more(
    pub(crate) fn asks_more(
    pub(crate) fn asks_the_project(self) -> bool {
    pub(crate) fn at_opening(&self, table: &Table) -> Vec<(usize, u32)> {
    pub(crate) fn begins(&self, kept: &[u8], file: &[u8]) -> bool {
    pub(crate) fn begins_as_before(&self, now: &impl Fn(&str) -> bool) -> Result<(), String> {
    pub(crate) fn begins_as_before(self, now: &impl Fn(&str) -> bool) -> Result<(), String> {
    pub(crate) fn behind_the_items(&self) -> usize {
    pub(crate) fn but_the_interface(bytes: &[u8]) -> Result<Header, String> {
    pub(crate) fn by_its_seal(&self, kept: &[u8]) -> (usize, Box<[u8]>) {
    pub(crate) fn bytes(&self) -> usize {
    pub(crate) fn bytes(&self) -> usize {
    pub(crate) fn counts_goals(self) -> bool {
    pub(crate) fn cut_to_head(mut self, mut bytes: Vec<u8>) -> (Vec<u8>, HeadAlone) {
    pub(crate) fn denotes(&self) -> impl Iterator<Item = &str> {
    pub(crate) fn denotes(&self, seen: Seen) -> impl Iterator<Item = &str> {
    pub(crate) fn ends_at(&self) -> usize {
    pub(crate) fn ends_at(self, bytes: &[u8]) -> usize {
    pub(crate) fn forgets_what_it_saw(&mut self) {
    pub(crate) fn has_a_row(&self, file: &[u8], such: impl Fn(&str) -> bool) -> bool {
    pub(crate) fn hash(self, kind: crate::records::ReadKind) -> Option<antt_text::hash::Digest> {
    pub(crate) fn its_turn_is_over(&mut self) {
    pub(crate) fn keep(
    pub(crate) fn knows_what_it_read(self) -> bool {
    pub(crate) fn lacks_lines(&self) -> bool {
    pub(crate) fn late_modules_named(
    pub(crate) fn line_put_aside(&self) -> Option<std::sync::Arc<[u8]>> {
    pub(crate) fn load(
    pub(crate) fn module(&self) -> usize {
    pub(crate) fn modules_denoted(
    pub(crate) fn names_modules_as(&self, file: &[u8], named: impl Fn(&str) -> bool) -> bool {
    pub(crate) fn of(
    pub(crate) fn of(items: impl IntoIterator<Item = ItemRef>) -> Own {
    pub(crate) fn open(dir: &std::path::Path, added: &str, reads: bool, writes: bool) -> BuiltIn {
    pub(crate) fn order_holds(&self, rank_of: &impl Fn(&str) -> Option<u64>) -> bool {
    pub(crate) fn order_holds(self, rank_of: &impl Fn(&str) -> Option<u64>) -> bool {
    pub(crate) fn parse_line(val: &str) -> Result<Vec<NotedDecl>, String> {
    pub(crate) fn passes(self) -> &'a [Row] {
    pub(crate) fn put_aside(&mut self) {
    pub(crate) fn read(self) -> Result<ReadLate, String> {
    pub(crate) fn refs<'g>(&'g self, g: &'g Globals) -> impl Iterator<Item = ItemRef> + 'g {
    pub(crate) fn saw_modules(self) -> impl Iterator<Item = &'a str> {
    pub(crate) fn seal(self) -> &'a str {
    pub(crate) fn serves_these_bytes_alone(self, limits: &antt_terms::store::Limits) -> bool {
    pub(crate) fn states_holes(self) -> bool {
    pub(crate) fn sum(parts: &[&[u8]]) -> String {
    pub(crate) fn take_up(&mut self, parsed: Option<rows::Rows>) {
    pub(crate) fn under(&self, name: &str) -> ShownUnder<'_> {
    pub(crate) fn under(self, head: &(usize, Box<[u8]>)) -> Option<(Header, TakenApart)> {
    pub(crate) fn valid_but_for_reads(
    pub(crate) fn whole(&self) -> Result<(Vec<u8>, Header), String> {
    pub(crate) fn with_its_rows(
    pub(crate) fn with_the_rest(self, bytes: &[u8]) -> Result<Header, String> {
    pub(crate) fn write(mut self) {
    pub(crate) fn written_as_before(
    pub(crate) fn written_as_before(
    pub(crate) fn written_otherwise(self) -> Vec<(String, Spelling)> {
    pub(crate) lines_gone: bool,
    pub(crate) saw_modules: Box<str>,
    reason = "the cache's own code: it writes and loads a module's saved file"
    resting: String,
    Result<antt_text::Outcome, antt_text::FrontError>,
    RoundTrip(String),
    row.kernel =
    row: &dyn Fn(&str) -> Option<GlobalId>,
    row: &dyn Fn(GlobalId) -> Option<Global>,
    row: rows::Global,
    row_answers(g, &prefix, &row, scope_name, &earlier, &|_| None)?;
    rows.sort();
    rows.sort_by_key(|d| d.span.start);
    rows: &rows::Rows,
    rows: Option<rows::Rows>,
    rows: rows::Rows,
    rows::Binder { name, instance }
    rows::Binder::of_json(v).map(binder_of)
    rows::Declared { name, kind, site }: rows::Declared,
    rows::Fixity { assoc, level }
    runs: [Vec<std::ops::Range<u32>>; 3],
    said[8] = resting;
    scope_globals: &GlobalTable,
    scope_globals: &GlobalTable,
    scope_globals: &GlobalTable,
    scope_globals: &GlobalTable,
    scope_globals: &mut GlobalTable,
    scope_globals: &mut GlobalTable,
    scope_globals: &mut GlobalTable,
    scope_name: &str,
    seen: Seen,
    session: &antt_text::Session<G>,
    session: &antt_text::Session<G>,
    session: &antt_text::Session<G>,
    session: &mut antt_text::Session<G>,
    session: &mut antt_text::Session<G>,
    session: &mut antt_text::Session<G>,
    shown.into_values().collect()
    shows: Option<std::sync::Arc<Shown>>,
    site.map_or(Ok(Span::default()), |site| {
    slots: Vec<u32>,
    Some((!silent).then_some(said))
    Some(json!({
    Some(json!({"name": row["name"], "kind": kind.name(), "pub": row["private"] == false}))
    Some(Shown::of(ReadsIn::decode(&list).ok()?.iter()))
    Some(Written {
    Some(Written {
    SomeGiven,
    Spelled {
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    STAMP.get_or_init(|| {
    stands.dedup();
    stands.sort();
    StandsAsJudged,
    stated.sort();
    static STAMP: std::sync::OnceLock<(String, Option<String>)> = std::sync::OnceLock::new();
    table.passes_said(g, passes) + &" not admitted".repeat(refused.count())
    table.table_made(&exports);
    table: &mut Table,
    table: &mut Table,
    table: &mut Table,
    table: &mut Table,
    table: &mut Table,
    table: &mut Table,
    table: &mut Table,
    table: &Table,
    table: &Table,
    table: &Table,
    table: &Table,
    table: &Table,
    table: &Table,
    table: &Table,
    table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
    table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
    table_of: &dyn Fn(&str) -> Option<std::sync::Arc<ModuleExports>>,
    text.map_or(Ok(Default::default()), |text| {
    text: Option<&str>,
    text: Vec<u8>,
    text_end: usize,
    tickets: usize,
    tickets: usize,
    tickets: usize,
    tickets: usize,
    type Module = (rows::Module, Result<Option<String>, String>);
    type Rows = (Vec<Import>, Set<GlobalId>, Vec<Module>, Vec<String>);
    type Target = Stated;
    Unadmitted(String),
    Unopened { reads: usize },
    use antt_text::digest::RefNames;
    use antt_text::FrontErrorKind::{Kernel, ResourceLimit};
    use antt_text::hash::Digest;
    use crate::records::{NAME_FREE, NAME_TAKEN, Read, ReadKind};
    use crate::records::{NAME_FREE, NAME_TAKEN, ReadKind};
    use crate::records::{Read, ReadKind};
    use crate::records::{Read, ReadKind};
    use crate::report::DeclKind;
    use std::io::SeekFrom;
    use super::*;
    use super::*;
    uses.map(|row| row.as_ref().is_ok_and(waits)).collect()
    v.as_array()?.iter().map(one).collect()
    Vec::from_iter(session.items()[before..].iter().map(|it| match *it {
    Vec<ItemRef>,
    waits_for: &dyn Fn(u32) -> Option<(std::sync::Arc<str>, bool)>,
    walks: bool,
    while out.len() < nodes.len() {
    while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
    while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
    while pos < head.len() {
    Whole,
    with_holes: bool,
    with_tactics: Option<Box<crate::session::ModuleText>>,
    Written(String, String),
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } = *limits;
    } = arena_asked_for(arena);
    } = t;
    } else if declared.kind != row.kind {
    } else if declared.site != row.site {
    } else {
    } else {
    } in modules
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
    })
    })
    }) {
    }))
    }))
    });
    });
    });
    });
    });
    });
    })?;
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
#![allow(
#[allow(clippy::too_many_arguments)]
#[allow(clippy::too_many_arguments)]
#[cfg(all(test, bazel_build))]
#[cfg(all(test, not(bazel_build)))]
#[cfg(bazel_build)]
#[cfg(not(bazel_build))]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Debug)]
#[derive(Default)]
#[derive(Default)]
) -> (
) -> (Globals, Result<Loaded, Refused>) {
) -> (Option<antt_text::FrontError>, Vec<ItemRef>) {
) -> (Vec<crate::records::Read>, Vec<u8>, [String; 2]) {
) -> antt_terms::syntax::ArenaCapacity {
) -> Option<Option<Says>> {
) -> Option<Shown> {
) -> Refused {
) -> Result<(), String> {
) -> Result<(), String> {
) -> Result<(), String> {
) -> Result<(), String> {
) -> Result<(GlobalEntry, Global), String> {
) -> Result<antt_text::Outcome, antt_text::FrontError> {
) -> Result<crate::ast::Passes, String> {
) -> Result<Global, String> {
) -> Result<GlobalEntry, String> {
) -> Result<GlobalEntry, String> {
) -> Result<HalfOpened<'static>, crate::by_need::NotEntered> {
) -> Result<KernelRef, String> {
) -> Result<Loaded, crate::by_need::NotEntered> {
) -> Result<ModuleExports, String> {
) -> Result<Value, NotWritten> {
) -> Result<Value, NotWritten> {
) -> Result<Vec<crate::session::DeclReport>, String> {
) -> Result<Vec<crate::session::DeclReport>, String> {
) -> Result<Vec<crate::session::DeclReport>, String> {
) -> Result<Vec<crate::session::DeclReport>, String> {
) -> Result<Vec<ItemRef>, NotWritten> {
) -> Result<Vec<ItemRef>, NotWritten> {
) -> Result<Vec<ItemRef>, NotWritten> {
) -> Result<Vec<u8>, antt_text::binary::NotEncodable>;
) -> Result<Written, NotWritten> {
) -> Result<Written, NotWritten> {
) -> Vec<ItemRef> {
) -> Vec<usize> {
) {
) {
) {
) {
)]
// ============================================================================ reading
// ============================================================================ the header
// ============================================================================ writing
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!
//!
//!
//!                                       (`antt_text::show::Gives`). One that gives just the module's own levels has a `passes` line too
//!                                       (`crate::incr::reuse::encode_reports`), with goals, whole or counted, the
//!                                       (`crate::incr::reuse::encode_skipped`)
//!                                       (`crate::scope::Led`); nothing after the key when there is none
//!                                       (`crate::session::TacticCall`). It is believed, and a host may go by it
//!                                       (`rests_on`, format 52); `[]` when it has none
//!                                       (an item, or since format 32 a spelling asked of its table),
//!                                       (format 16; VALIDITY, below); nothing after the key
//!                                       14): a list with one entry per declaration that has a
//!                                       35 the line also stated that module's content hash (BYTES, below)
//!                                       37), by their places in bytes of the text;
//!                                       39); nothing after the key when there is
//!                                       52; AXIOMS, below): a sorted list of
//!                                       `-` out of reach, or the text through a module that passes it on.
//!                                       `["CoveredName", [start, end], spelling, module, [name, …]]`: the
//!                                       `[]` when none has one; the messages as the session that
//!                                       `[declaration, tactic, in an abstract body, start, end]`
//!                                       `[module, name]`; `[]` when there is none
//!                                       `[stable name, marked ←]`, and `[]` in every other row);
//!                                       `alone`: this budget and no larger one
//!                                       `antt print` lists them in words
//!                                       `crate::records::ReadKind` — name, hash and, since format 26,
//!                                       `crate::scope::PathRead`), each spelling once, in the order in
//!                                       `crate::scope::Walked`), sorted: each by its own whole name, with
//!                                       `i` if it only declares an item that was named
//!                                       `Prim`/`Prim.Axiom` left out (the import graph is built
//!                                       `shallow_exports_hash`): of its `pub` rows, of all its rows
//!                                       A dot or two behind the name say where an item of a block ends (`Around::as_asked`)
//!                                       a module: spelled nowhere, at the place of that name. A later
//!                                       a name table, then per read its kind —
//!                                       A path that goes through rows has two dots and the
//!                                       a place in this file is a range of the source or one of these
//!                                       a run that loads the module can still show them (format
//!                                       among the reads: `ReadKind::Named`). Until format
//!                                       and what it gives (`antt_text::show::Applying`). What was printed need not be among what the file keeps.
//!                                       another module of which the display asked, while the module was checked, how
//!                                       any number of these (format 40): the rows of the module's table under each
//!                                       arena of a run that elaborated the module; one line or
//!                                       at (format 23): the owner of something that its reads name
//!                                       AXIOMS, below), encoded as those of the
//!                                       Behind `-` (format 87), for each path to the item that gives arguments: the module, the names behind it,
//!                                       bits are the `mod` lines above the module that are not `pub`,
//!                                       by far the longest line, parsed when first asked for
//!                                       by their signatures (`--allow-holes`; format 17;
//!                                       bytes of the text, and `p` if the name stands behind `package`
//!                                       came as a part (`crate::carried`)
//!                                       content hash is made of that list and the whole table's hash
//!                                       count bytes of the text; `[]` when there is none. A later run
//!                                       counting bytes of the module's source;
//!                                       declarations that were not admitted
//!                                       declarations that were plainly skipped, encoded as those of the
//!                                       definition's place, and which other items must be in a
//!                                       each by the place of its line among the import and saw lines
//!                                       each entry a list that begins with its kind.
//!                                       each view that this module's scope check WENT THROUGH, or handed
//!                                       elaborated the module printed them ([`NotedDecl`])
//!                                       file (header lines and body) but the list of what the module
//!                                       format 18 each row has a "set": a `ruleset`'s members, each as
//!                                       format 43: `crate::report::NoteKind::key`), the offsets
//!                                       from the library's root down. The file then holds some of the module's
//!                                       from these without re-parsing the source; format 11).
//!                                       header gives the spelling both to an item and to the module, and
//!                                       holes line are, each with how far its signature got and the
//!                                       holes line are, each with the axioms that it rests on
//!                                       IN PART, below): the reports of its
//!                                       in the last <bytes> bytes of the body region (`ARD2`,
//!                                       included since format 29
//!                                       is `pub`. A part has them for the rows that it shows
//!                                       is marked so; `own`: only the module and those below it see it, and it is
//!                                       it is that module's table which gives the
//!                                       it is written where its whole name would stand, or a path down from a
//!                                       item where its bytes begin, the kernel's name for it, a
//!                                       items (format 26; `shows`): entries shaped like reads. The
//!                                       items (format 45; `crate::by_need`): of each
//!                                       items and rows, with a list of clusters in place of the items; its
//!                                       items, then what the module shows, then the reads blob if any)
//!                                       judged and reported by them
//!                                       kept only if the module's text has a `mod` line, or a row of its spelling
//!                                       kind of note, message], …]]` (the note's kind since
//!                                       likewise (format 87), the rows whose lines give arguments, each with what it gives
//!                                       made of other modules' items (format 12): n of them,
//!                                       members of the item cover those names of the module. With two
//!                                       mentions that it was skipped for
//!                                       module's own name behind it
//!                                       module's whole name (`crate::elab::around::Node`): a run that leaves the module
//!                                       module-named,
//!                                       more entries, a module's name and `true` or `false` (format 47):
//!                                       name to both, the spelling is a path of the text that goes
//!                                       Never compared, ordered or hashed; only their NUMBER is gone by:
//!                                       never judged apart from the session (VALIDITY, below)
//!                                       none. Stored and handed back with what is reported at a ticket.
//!                                       note, `[name, kind, [start, end], [[[start, end],
//!                                       nothing after the key when there is none. A later run warns of
//!                                       of what it reaches, sorted
//!                                       offsets counting bytes of the module's source; `[]`
//!                                       one per direct import, by its name: the hash of its table in
//!                                       one per other module that this module's elaboration looked
//!                                       or `w` if not; nothing after the key when there is none. Among
//!                                       or a module whose table an import's leads into; with the
//!                                       other view. Since format 32 what was asked of a view by name is
//!                                       qualifier above its module, with the answer: `=` so,
//!                                       reads, list what the module SHOWS its readers of its rows and
//!                                       run asks the tree of `mod` lines where these lead, and need not
//!                                       says of a module that it leaves unopened
//!                                       scope / interface / body / con-shared / name-taken /
//!                                       scope-check the text to know
//!                                       session with it. A part has its index there
//!                                       several (format 15; the arena since format 31; VALIDITY, below).
//!                                       shows, which the content hash covers
//!                                       since format 30). A module that a run leaves unopened is
//!                                       source line, its table's hashes and its interface line say nothing
//!                                       spelling by which it passes on an item of another module, each with the item's
//!                                       steps above it (`crate::carried`); the number's
//!                                       table's hashes as on an import line
//!                                       that a reader can see of it, and of nothing else
//!                                       that could not be had, written as on the line above
//!                                       that the name stands in, and `n` if a name led into the module or
//!                                       the bare module name in a session with no library)
//!                                       the module that owns what it names; `encode_reads`);
//!                                       the path's, and the path stands behind `package` or not. The offsets
//!                                       the place of the first name that led to it, in bytes of the text
//!                                       the step limit, the byte budget and the room of the term
//!                                       them again, and goes by them for the module's place in the
//!                                       them, with `p`, what a name stands for behind a row that denotes
//!                                       through it, on a `use` line or in a declaration, the place is
//!                                       ticket that its table gave out, by the ticket's number (format
//!                                       to a plug-in (format 26: the `pub` rows, all rows; `-` for any
//!                                       unfolding order
//!                                       unopened answers the question of the `written` lines from them. `pub`: the row
//!                                       VALIDITY, below), encoded as a record's are, toil
//!                                       warns of them again
//!                                       was checked (format 23): the first segments of the names
//!                                       were not all recorded (format 23): the file is then
//!                                       when it has none
//!                                       when there is none
//!                                       whether the file carries EVERY read this module's groups
//!                                       which they were first read: the names as spelled (`M._` for `use M.{}`), the place in
//!                                       whole name, and (format 41) its rows that denote modules, each with that
//!                                       whose numbers one group's elaboration went by, least first,
//!                                       with the answer (`AskedOutside`)
//!  and references-by-stable-name, then per item its reachable term nodes>
//!  derived them from), records; private ones included (bodies name them) —, each after what it
//!  mentions, in the binary form of antt-text's `binary` module: per-file tables of names, levels
//! ([`Header::not_without_holes`]; the reader of the body refuses such an item to any other run,
//! ([`MadeUnder::beside`]): every line states limits under which some run made this file, and a run
//! (`crate::incr::Recorder::limit_felt`), and such a module gets no artifact ([`NotWritten::FeltTheLimit`]), unless the limit is one that a file states:
//! (`Header::written_as_before`). BYTES (format 35): a file states nothing of a lower module but what its check read of
//! (`scope::Asked::of` says why). INTEGRITY (`Header::intact`): the digest line is a
//! (`std.Path`; docs/packaging.md §2.2), in its own library's sessions and in a
//! (block number, level count, parameter count per block), since format 22 whether it is marked `unfoldable`, and since format 33
//! --@ antt-checked <FORMAT>
//! --@ applies <pub | own> <item | module> <spelling> <name> <gives>
//! --@ asked <kind> <word …>             any number of these: what the check asked of the project or of its host,
//! --@ axioms <one line of JSON>          the reports of its declarations that are AXIOMS (format 41;
//! --@ body <n>                          the header's last line: n bytes of body follow (the
//! --@ content sha256:<hex>              the module's CONTENT hash (format 23; `content_hash`): of all
//! --@ covers <pub | own> <text>         likewise, each text `Q.x` that a member covers (`crate::elab::around::Covered`)
//! --@ declarations <n>                  how many surface declarations it admitted (for a summary)
//! --@ digest xxh64:<hex>                a checksum (XXH64 since format 30) of every other byte of the
//! --@ directory <bytes>                 how long the file's DIRECTORY is, which stands in the body behind the
//! --@ exports sha256:<hex> sha256:<hex> the hashes of the module's own TABLE (format 26;
//! --@ handles <n …>                     of a module that a host built: the host's own handle for each
//! --@ head xxh64:<hex>                  a checksum of the lines above, the file's HEAD (format 25; XXH64
//! --@ holes <one line of JSON>           the reports of its declarations that have HOLES and stand in
//! --@ import <module> <sha256:<hex> | -> <sha256:<hex> | ->
//! --@ imports-written <name …>          its imports as written, in source order, the built-ins
//! --@ interface <one line of JSON>       the elaborator's tables for the module's names (below; since
//! --@ items <n>                         how many kernel items the body holds (format 24): what a run
//! --@ kernel <build id>
//! --@ library <name>                    the module's library (empty for a session with none)
//! --@ limits steps <n> bytes <m> [alone] nodes <k>
//! --@ module <library>.<module>        e.g. std.Path (NAMES, below;
//! --@ natives <name …>                  the native extensions whose module its source names
//! --@ not-had <name …>                  only if there is one: the modules to which a path of the text led and
//! --@ notes <one line of JSON>           the module's NOTES (remarks that are not errors), so that
//! --@ over-parts                        only if the module reached, where the file was written, a module that
//! --@ part <n>                          only in a PART of a module, which a step of a build carries for the
//! --@ passes <pub | own> <item | module> <spelling> <name>
//! --@ paths <name start end how …>      the dotted names of the text that were read as paths (format 36;
//! --@ reaches <name …>                  what the display took for a module's name while the module
//! --@ reads complete <n> <bytes> | incomplete
//! --@ refused <one line of JSON>         only in such a file (format 53): the declared names of its other
//! --@ rests-on <one line of JSON>        the axioms that the module's kernel items rest on (format
//! --@ saw <module> <sha256:<hex> | -> <sha256:<hex> | ->
//! --@ seal <hex>                        the SHA-256 of all that the file says (format 98; `seal_of`)
//! --@ shows <bytes>                     how many bytes of the body region, between the items and the
//! --@ skipped <one line of JSON>         only in the file of a module that was NOT ADMITTED WHOLE (format 53;
//! --@ source sha256:<hex>               the module's source bytes
//! --@ stands <n …>                      any number of these (format 27; `Header::order_holds`): modules
//! --@ tactics <one line of JSON>         only if the check was asked for it: the calls of tactics, each
//! --@ unowned                           only if some read of it was found to be nobody's, or its reads
//! --@ unused <start end …>              the leaves of the header's `use` lines that nothing uses (format
//! --@ walked <name start end how …>     the modules that the reading of the text's names led to (format 34;
//! --@ warnings <one line of JSON>        what the header is warned of beside the unused leaves (format 44),
//! --@ written <name> <= | - | text>     any number of these (format 40; `Header::written_as_before`): an item of
//! 17): under `--allow-holes` a module every declaration of which is admitted or
//! <the admitted kernel items — definitions, data declarations (as the signatures the kernel
//! ```
//! ```text
//! `antt_text::binary::Bodyless`, whatever the header says), and loads it whole: it is never left unopened. A run without the flag does not take that file.
//! `modules` takes its module) and the levels that a name passes, under `at` in a row of `uses` and, for a set's members, under `set-at` in its row (`antt_text::show::Passes::text`; `..` for a line `use (a.b ..)`); in a row of `globals`, `at-least` (the bounds of its level parameters); `blocks` (format 95: the named blocks, whose rows lie in the same lists, spelled `X.Y f`: `antt_formats::rows::Block`); in a row of `exports`, `shut` (passed on without `unfoldable`). Everything session-allocated (ids, file numbers) is written as a name or a
//! `Prim…` names as they are). The file carries those names as the session has them: nothing is
//! `ReadKind::Named`; so the module's import lines and unqualified names resolve as
//! `skipped` line, with the errors that the first run gave. While the file states a refusal, a run makes the module from source, words the refusal anew and takes nothing of the text
//! `tests/plugin_uses.rs`, `no_file_that_rests_on_a_hole_is_taken_where_a_path_alone_leads_to_it`).
//! `unfoldable`); `modules` — the rows that denote modules (format 22: spelling, the module's name, whether the line
//! a fault of antt's own). A run under `--allow-holes` writes and takes one like any other run: its file may state holes too, and is then for such
//! A file above does not state the hole beneath it. So once the
//! a limit's value and can leave a declaration admitted says so when it does
//! A module that imports none, itself or through its imports, elaborates to the same items in the
//! a module with an axiom gets an artifact like any other, which serves every run. Its body holds each axiom as a
//! A module's CHECKED ARTIFACT: its admitted kernel items in their binary form plus the
//! A source-only marker (COVERAGE) is one per module like the artifact: a module whose
//! a yes that it could perhaps not have reached itself. Whatever depends on
//! an implicit one exactly, a bit for each from the next position on, `"args:6"`; a constructor's row goes on with its type's parameters), its `module _` prefix
//! and every reader of the whole body is handed those names (`antt_text::binary::Bodyless::Exactly`) and refuses the whole body on any difference. A reader
//! and holds the whole file before it goes by more of it. The one file `antt check FILE` is
//! and no exit status reads it (its
//! and only where a module has them, `takes` (the number of level parameters of its `module` line, or of `M`'s, under `use (M ..)`), `taken-at` (the levels at which a row of
//! and so are antt-text's binary writer and reader (`antt_text::binary`):
//! and the `mod` lines above the modules that it reaches, and from what other libraries pass on (`crate::passes`). PLUG-INS: a module that its plug-in fills is held as a text is. What the plug-in
//! and the byte budget of the run that elaborated the module, and a run uses it when it has that step limit and
//! and what a load believes is what those bytes decode to,
//! and which modules they belong to. `antt check --no-cache` reads no file of the cache and
//! anything else is not asked about. The tests: every table that the module's scope check went through, or handed to a
//! anything that the module's elaboration is RECORDED as having looked at is seen, with no timestamps, and a change in
//! are the same in every session that holds them; a file's reads are compared in whichever session
//! artifact holds, and it is loaded. A run that may leave modules unopened first tries to judge the file APART from the
//! artifact is believed (TRUST, below).
//! asked about is always elaborated from source (its imports come from artifacts); `antt check
//! asked of an import's table by name (`Filling::named`), and what antt asked while it read a term for it, is among the reads. A table
//! at least that budget, or that very budget if the line says `alone` ([`Header::not_for`]). Where no task goes over the budget, the same elaboration
//! base of every check that uses it (signing would move that trust, not end it: as above),
//! below; a header of text lines, then a binary body; `antt print X.oantt` lists one for a reader):
//! beside the two: how many term nodes the session's arena had room for. It is a session's limit and not a
//! body that is wrong can end a LATER check with an internal error rather than a
//! build cannot read its own output; that case — an undamaged file this build wrote and its loader
//! by the steps that are left. A run under other limits elaborates the module itself and adds its own line to those of the file
//! cache directory can write a valid-looking artifact. So the cache directory is in the trusted
//! carries must be a position of the module's source, [`Header::sites_fit`]). (What signing the
//! check this run (`antt_terms::trust`; [`cache_grant`]). The validity and
//! checks everything.
//! checksum (`crate::checksum`) of the rest of the file as written — header, interface and body, but for the list of what the
//! constructor or field belongs to, and for a field the fixity its record's body declared),
//! counts whole where the plug-in was handed it (`Filling::import`, `Scope::exports`), where the module uses its own syntax (all its
//! COVERAGE: a module that can have no artifact, not even in part (the cases just named), or whose written body a later load
//! current source's, each module on its `import` and `saw` lines has a file that this run wrote or took (and, of a file in the cache's own directory, the session asks that the module still reaches each module of its own library on its `saw` lines), and two tests hold — so a change in
//! declaration span, kernel reference BY NAME, level-parameter
//! definition with NO body, and its axioms line holds their reports. The line stands in the HEAD, so a run that takes the file, loaded or
//! definition with NO body, its holes line their reports, and only a run under the flag uses it
//! denote what it declares itself (spelling, local global index, fixity, and since format 22 whether the row
//! dependent's alike, and its kernel names follow it (`std.Path.refl`; the built-in
//! DIR` loads every module of the project and its dependencies whose artifact is valid and
//! driver until the `antt_library` rule exists, removable without touching the format.
//! elaborated. Two things beside the reads are held in either case, since no read sees them: the order of the modules whose numbers the
//! elaborates the rest. THE LIMITS (format 15): the file states the step limit
//! elaboration of the module and the kernel's check of its items too: a valid
//! elaboration sees, and which names are exported (bounds-checked; WHICH kernel item a name
//! elaboration went by (`Header::order_holds`), and how the items are written that a note shows and the header does not bring
//! elaborator's interface for its names, written after the module is elaborated and read by an
//! elaborator's table, in order: name, scope kind (with the LOCAL index of the sort or record a
//! file's HEAD alone when it builds the graph ([`read_head`], `Header::head_intact`; format 25), and reads
//! files would and would not change: docs/parallelism.md, "Signed
//! fixities, dotted paths `R.f`, derived members `C.encode` — are held by the scope reads'
//! for the sake of a row that passes a name on, and no such row was asked for, the first one's spelling counts as asked for. A table that has
//! FORMAT (one file per module, `<library>.<module>.oantt` — NAMES,
//! from the file, unless the record of what was judged keeps the refusals. NO SUCH FILE is written where something was not admitted for a reason that says nothing lasting of the text (a limit of the run, a caught panic,
//! half, over the whole module) — then what re-elaborating the module would produce is what the
//! has enabled them all ([`Header::not_without`]). What it needs through its imports is not in the
//! importer INSTEAD of elaborating the module's source again (docs/packaging.md §4 "first form";
//! IN PART (format 53): a module that was not admitted whole gets an artifact all the same. It holds what was admitted. For a declaration that was
//! installed after the kernel's scope pass alone (no typing), so a
//! integrity rules above establish that the file is undamaged and CLAIMS
//! INTERFACE line decides the implicit skeletons and fixities a dependent's
//! interface-record hashes instead), the reads section is complete, and every recorded read
//! is a read whose hash says whether the name was admitted, so a reader goes stale when that turns. THE MODULE ITSELF is taken from such a file if the `refused` line is absent:
//! is marked `pub` and whether `unfoldable`); `uses` — the rows that its `use` lines made (format 22: spelling, the
//! is marked `pub`); `derived` — §6.7's derived definitions per data declaration, by
//! is recorded "source-only" (`SOURCE_ONLY_MARK`, with the
//! it passed over, if that file held in every other way and is the very file that the run made, but for those lines
//! it. So its bytes follow from the module's text, what its check read, the names and import lines of the modules below,
//! judged like any others, by VALIDITY (tested in `crates/antt/tests/cli_holes_filled.rs`). AXIOMS (format 41):
//! kernel names; `beside-a-child`, only where there are any — the spellings of the rows that are spelled like a child which a `mod` line declares;
//! kernel's lists of mentions, with a hash of the axioms that the item is or rests on. While those reads hold, the line is what a check from
//! left as it is until the source or the build changes; any other is written anew by each run; `antt check` counts such modules. (No
//! left unopened, reports those rows, and its verdict and its list of axioms (`crate::session::axioms_of`) are those of the run that elaborated the
//! line and need not be: a module's file is taken only if each module that it looked at has a file that the same run wrote or took.
//! marker is put over an artifact of this build and source that the run left unused only for its
//! matches it was damaged after it was written (truncated, edited) and is treated as absent: the
//! meets it; and a module has one file and one RECORD PACK (`crate::records`), which a dependent's
//! mention, at any remove, through the bodies of abstract definitions too. A body below can take up an axiom and move nothing else that this
//! module has a file without holes, whether the run found one or wrote one over the holed file, the files above are
//! module is elaborated and a fresh artifact written. A damaged file is not evidence that this
//! module read. So the file has a read (`ReadKind::RestsOn`) for each item of another module that one of its items mentions, taken from the
//! module shows, which is held to the content hash when it is read; a file that no longer
//! module-local index and re-allocated by the reader.
//! module. An axiom that came in unreported would be the one fault that such a list may not have, so the line is held to the body on both
//! NAMES (format 19): a module has ONE name, its library's and then its own
//! names, implicit skeleton (since format 85 `{"instance": "x"}` for `⦃x⦄`), §4.11's verdict per telescope position (with the later positions that determine
//! no bytes that the reader does not give back as the checked items. Every such item
//! not, its interface has a row that stands for nothing in the kernel, as the session's table has, and one of two lines of the head names it. The file is for the module's
//! nothing would write.
//! object files" and the paragraph after it.) The NOTES line decides only
//! of single items (`crate::by_need`) is handed them too, and refuses an item with no body that they lack; whether each name has its item it does not see, and there the
//! offsets are checked against the source before they are used, [`Header::notes_fit`]). So are
//! one, by a `use` line or by a path alone. The run puts no marker over that file, which serves runs under the flag (tested in
//! own axioms line. What a module RESTS ON (format 52) stands on its rests-on line: the axioms that its kernel items
//! own name, of its kind, `row_answers`; and every declaration site it
//! own options' sake, or for the sake of what else its session holds: the file serves other runs.
//! owner held to what that owner's file shows. If that holds, the module is left unopened; if not, it is
//! plug-in, hashes as recorded, and what it asked of a table by name reads as recorded (format 32:
//! READERS first: they find a content hash, tables and a list of what the module shows, so they get artifacts of their own and are judged by VALIDITY like any others. A mention of a name
//! reason) for its current source and this build: it is elaborated from source in every run. A marker that says that a load refused the written body is
//! records that it was admitted on trust, and `antt check` / `antt report` say how many were
//! refused before admitting anything (its digest intact: bytes this build wrote and cannot read),
//! refuses — is what the source-only marker below records. A run that may leave modules unopened reads and holds the
//! runs alone. It writes none where a declaration stands in and keeps more than goals, as with a probe. One that lies in a directory below the cache's own is not taken. No part is made of one (`crate::carried`).
//! runs to the same end under a higher one (in one admission order: docs/tooling.md). With more steps it need not: tactics and the search for a blank size their work
//! runs, each of which held little, put in the cache. What the line does is keep a run with LESS room than a file's maker from taking
//! same steps whatever is enabled, so one file serves runs with the flag and without. HOLES (format
//! session (`Header::asks_more` says when it can): every table as recorded, and each read that has an
//! session and the library's own write and use in turn.
//! session until its source or the build changes.
//! session/checking.rs, `for_other_limits`. None is written for a module that has no file only because it names such a module, or one that
//! sides. [`write`] returns no bytes unless the items that the kernel holds with no body are exactly the declarations of the two lines,
//! since the run read the place: session/files.rs, `record_source_only`.)
//! STABLE NAME of what the row denotes, another module's, fixity, whether the line is marked `pub` and whether
//! stands for is held to the kernel: each row must name the item the kernel knows by the row's
//! stands in by its signature gets an artifact too. Its body holds each such declaration as a
//! stated imports), and where the module cites an item for the sake of what the table reaches (`session::entry::MayCite`). Where it cites one
//! steps or bytes. If bytes were met, its line says `alone`: it serves no larger budget. A check that carries says so of all that imports the module too. NATIVE EXTENSIONS (format 16): the file names
//! still reads the same in this session (`crate::incr::first_stale_read` — exactly the per-group reuse rule's validity
//! SYNTAX counts whole for whoever asks it anything. One that has an identity or a reach and no syntax is asked like any other
//! task's, so it promises less: a run with as much room need not be able to check from nothing all that many
//! the binary body since format 10). The importer skips parsing, scope checking and
//! the body is the ENCODED form of the checked items,
//! The BODY's items are admitted on the verdicts recorded when it was written, with no kernel
//! the cache directory under which `antt check` looks it up (`session/options.rs`, `Cache`) is the interim
//! the DECLARATIONS count, which a summary prints, and the LIMITS lines, which decide which runs
//! the digest is a checksum, so it detects damage, not authorship — whoever can write the
//! the extensions whose built-in module the module's own source names, and a run uses it when it
//! The interface line is a JSON object: `globals` — per global the module entered in the
//! the run printed and has no file of. And none goes over a whole file of this build and source that another process has written
//! the run's limits and the build; and, since format 40, where a `written` line has an answer, from the `deps` of the module's library
//! then all that was not admitted in it was PLAINLY SKIPPED, for resting on what was not admitted, and a run that takes the file, loaded or left unopened, reports those rows from the
//! they did; names reached THROUGH an import's table rows — an opened record's fields and their
//! This is the artifact docs/packaging.md §3's per-file Bazel action will produce and consume;
//! to be this build's record of admitting these items for this source against these imports;
//! translated on the way in or out. So the content hashes of a module's items, which go by name,
//! TRUST: a check either uses the cache or does not (forged or corrupted `oantt` files are no
//! use the file: an edited one lets a run load what it could not have elaborated within its own.
//! uses the file when it fits any one of them. THE ARENA (format 31) stands
//! VALIDITY (`Header::valid_for`): the kernel build id is this binary's, the source hash is the
//! verdict (docs/soundness-ledger.md I13). [`write`] narrows the writer-and-reader part: it returns
//! what antt prints and reports of a loaded module's notes: no item, no interface, no verdict
//! whether it is private; `exports` — the rows of the module's table that
//! While the module's text keeps its holes, such a run writes no file for it, so it takes no file of a module that looked at the holed
//! worry). One that does believes a valid artifact whole. The
//! writer's word stands, as it does for a file that is left unopened. The list of the axioms that a run reaches is made of each module's
//! written body some session could not read back or re-admit is elaborated from source in every
///
///
///
///
/// ([`crate::incr::reuse::encode_resting`]). Last, the value of the `tactics` line.
/// ([`crate::records::ReadKind`] says which). Here each thing has a key of its own, by the kind, so that no reader need cut a name or know a constant. `Err`: the
/// ([`crate::session::CheckOptions::cache`]; the module doc,
/// ([`crate::session::numbered`]). `table_of`: the table of a module loaded before this one, by its name, as any
/// ([`Header::asks_more`]). `None` if the bytes do not parse as this format's header.
/// ([`Header::states_holes`]): the file is not parsed, digested or used for anything. It is left alone while it is of the module's text.
/// ([`row_answers`] and its neighbors) is not written: `NotWritten::NotReadBack`, a bug in antt that
/// (`antt_text::binary::Bodyless`: refused before anything is admitted).
/// (`antt_text::binary::read_back`), or this is `NotWritten::NotReadBack` and nothing is returned.
/// (a loaded module has none); the rest are appended. Its owner indices count its own rows; its
/// (name, kind), as the file has it: [`Shown::hash_of`] finds an entry.
/// [`HalfOpened::late_modules_named`], of these rows.
/// [`Header::shown`] of a file of `length` bytes that begins with `head`, if its content hash is `content`. That hash seals the list, so the head is not parsed, and of the rest only
/// [`item_name`], on any thread.
/// [`kernel_id`] taken apart again, for whoever is shown a file's `--@ kernel` line and is not to cut it by hand ([`Header::json`]): the format's number, this
/// [`load`] BY NEED (`crate::by_need`), of the module number `k` of the loader's: the file's data declarations enter the kernel, with
/// [`NameRow::passes`]
/// [`row_answers`]' counterpart for `Table::derived`, held by the writer and the reader alike.
/// [`rows::Use::home`]
/// [`take_on_trust`] of some items of a module's body and not all (`antt_text::binary::Opened::decode` says what `which` and `after` are).
/// [`take_on_trust`] with no table at hand. The caller owes [`note_what_came`] of the items that it gives.
/// `/proc/self/exe` opens that file even after a rebuild has put another at its path. `Err`: why
/// `by_need`: `Some` in a load by need: the row of a definition, a record or a field of the module that has not entered the kernel (`Table::by_need`) is
/// `bytes` were parsed to. `with_holes`: the line is for the record of the runs under `--allow-holes`. `walks`: the line lists modules that were walked, at places that may be tickets. `None`: the head is no text, or it states a hole and the line is for the plain
/// `devloop.sh` fails otherwise. It is private to this file, where [`take_on_trust`], [`take_on_trust_unnoted`], [`take_some_on_trust`] and [`give_on_trust`] ask for it.
/// `GlobalTable::entries` itself).
/// `gv`, the row of a definition, a record or a field that has not entered the kernel, under the id `id` ([`crate::carried::shelf`]). Its cluster has `count` rows, from the id `first` on.
/// `holed`: `None` where the file states no declaration with no body, and any such definition is refused;
/// `lines`: whether a part imports a given module. No read holds what its rows name, so that is to be of those modules.
/// `module` is the module's name, and `rank` its number in the unfolding order, from which its definitions get theirs
/// `origin` as [`enter_tables`] moves it, is one `holds` accepts: a range of the source text on
/// `passes` as a reader is held to it: with a word for each line that was not admitted, so that its admission moves the hash.
/// `prefix`: what the module's kernel names begin with. A slice that [`enter_tables`] would refuse
/// `row`: an EARLIER row of the same slice, by id (a constructor's sort, a field's record). `waits_for`: of a row that waits for its item, the kernel's name
/// A `--@ warnings` line's value read back. `None`: it is not a list of `["CoveredName", [start, end], spelling, module, [name, …]]`, each perhaps with a module's name
/// a check another, to show that the cache's writers refuse bytes that do not read back.
/// A data declaration is named by its FIRST sort (mutual declarations have several; the kernel
/// a data declaration's hash under each of its sorts' names, a
/// A file that is read whole after its head: where it lies, and the head and the text to which it is held ([`crate::by_need::Late`]).
/// A hash of the sources this crate was compiled from. `build.rs` makes it, but a Bazel build runs no build
/// A module of which the loader has the items and the directory, and whose rows have not been entered.
/// A module's artifact as written: the file's bytes and the module's content hash ([`content_hash`]).
/// a module's check reports on every run. `in_part`: the slice is a module's that says of itself that it was not admitted whole ([`Stated::in_part`]). Of any other slice a row that stands for
/// A name of a [`Shown`].
/// a note inside the file ([`build_id_of`]). Read from the file the process was started from:
/// A row's site, moved to `origin`. A row that states none is sited at 0..0, unmoved.
/// A spelling of the table `t`, as its file has it.
/// admitted on trust ([`cache_grant`]), as whole as `Session::load_items` says. The loader refuses an item whose name does not begin with the module's name
/// admitted on trust ([`take_on_trust`]), then enter its names in
/// After a panic a file that this run may write is removed, so that the next run goes through.
/// All that one view of a module's table says of one SPELLING ([`spelled`]): what a scope check can learn by asking for it.
/// all that they need; every row of its interface is entered, and the row of a definition, a record or a field that has not entered waits for it ([`KernelRef::Waiting`]), under
/// An artifact found valid where its module reaches other libraries than its file says: the `--@ reaches` line brought up
/// An artifact with its `--@ limits` lines replaced by those of `pairs` and its digest line recomputed; the
/// An artifact's header lines, parsed.
/// an honest importer admitted for a statement it never made. The WRITER
/// an import line resolves against. (Who is held to that hash: `crate::scope::Asked::of`.)
/// An importer's file records it for each view that its scope check went through or handed to a plug-in, and, if it may have gone on, for each table
/// and a dot. And notes in `table` which of the kernel's items came in so, and that they are that module's ([`Table::took_on_trust`]):
/// and a truth value behind it, with start ≤ end and a name in each. Whether the places fit the module is [`Header::notes_fit`]'s to say.
/// and not "every id from here up", because what a session holds need not come in module by module.
/// another build's dependents import.
/// Another module's table stands in it by that module's name alone. So it is a function of what the module itself
/// another row.
/// anything of the cache file enters a table or the kernel ([`Header::sites_fit`] for an
/// are led into (which those are is under the hashes), so whatever was learned by going through them stands. What was asked of a
/// arena) is the caller's to report, and ends the run.
/// artifact aside or declines the record with nothing half done. `Err` names the first that does
/// artifact, `crate::records::Rows::sites_fit` for a record), so that a misplaced site sets the
/// As [`Header::modules_denoted`], over rows that are read already.
/// body and every other line as they were. `None` if the bytes do not parse as this format's
/// build it was). `None`: the line is not of that form.
/// by a name goes through these rows, so a row that bound `false` to the kernel's `true` would have
/// cache file is only as honest as whoever wrote the cache directory: the check runs BEFORE
/// character boundaries. A site is where go-to-definition and the editor's tables point, and a
/// constructors', a record's.
/// consumes it: every spelling in order with its fixity, the stable (kernel) name of the global it denotes, what kind of thing
/// crate's version, the stamp of the sources (`src`) and the linker's build id of the executable (`bid`; `null` for a process that could not tell which
/// declared in its place, if it does.
/// declared names, under `prefix` in the kernel, of the declarations
/// denotes a module, into that module's table, and on: each such table once (it is that module's one view from
/// derived-definition tables of the data declarations `datas`, and the table `exports` (a module's; a group has none) — with owner indices relative to the slice (the i-th member is local
/// Each asks the [`Header`] method of the same name.
/// Each returns the [`Header`] field of the same name.
/// each trio whole or absent (whoever asks after one may take the others):
/// else the declared names of the reports of the holes line and the axioms line ([`Header::without_bodies`]), which must be exactly
/// Enter an interface object's rows into the tables and return the export set it declares. Its first
/// entered all the same, and WAITS for the item ([`KernelRef::Waiting`]); with it comes [`HalfOpened::hashes_of_sets`]. `shelf`: where more rows of a part's tables lie. `some_wait`: [`crate::by_need::Loader::looks_up_late`].
/// entries and `origin` alone, so an install asks it before anything of the record enters the kernel
/// entries of one name stand together in another.
/// entry is not as its kind's entries are made.
/// Every kernel name `items` carry as their OWN: a definition's, a data declaration's sorts' and
/// Every spelling of which the view `t` says something, each once, in order.
/// exactly what the group itself entered, origin the group's first byte).
/// file, so that it need not spell the line's form itself.
/// first, which is admission order whenever that was already a dependency order).
/// from other code shares it, and every copy of one executable does. When there is no build id
/// function of the set, whatever order a session admitted them in.
/// go on to what such a set itself reaches.)
/// group's rows (`crate::records`) can take a refusal back exactly: each insert's key and the
/// hash of the sources this crate was compiled from (`build.rs`) joined with the LINKER'S BUILD ID
/// hash, whatever its kind. For some kinds the name is several things with a blank between, and the hash is no hash but an answer or a number
/// header.
/// here the module is known, and the kernel keeps only whole names. [`crate::session::on_trust_of`] reads the notes.
/// here). What an importer then reads OF each global is the other recorded reads' business.
/// holds every row to this too ([`interface_of`]), so no file or record antt itself wrote fails it.
/// How a check encodes kernel items for its cache: antt-text's `encode` by default. A test hands
/// How an artifact was found valid ([`Header::valid_for`]): the tables that its scope check consumed are as recorded, and
/// How many bytes `a` and `b` have in common from the start.
/// How many strings [`Says`] has.
/// How the entry `row` of a record's row differs from `declared`, the entry of the name the group
/// importer's, so the identity that stands for it is held by [`shallow_exports_hash`], with the syntax that
/// in a module whose kernel names begin `prefix` (the module's name and a dot): the item is
/// index i) and declaration sites relative to byte `origin` of the source. A module is one such
/// indexes each sort's name to the declaration).
/// is told as that. `otherwise`: what any other refusal is, given its words.
/// It is made of a list in the order of (name, kind), as [`shows`] gives one and a file holds it. Of a list in another order not every entry need be found.
/// it mentions (the kernel's own `mentions` lists; among the ready ones, lowest arena position
/// it reaches) is not in it: [`shallow_exports_hash`] holds that.
/// it, or why not.
/// item, such as which arguments of a record type's field are implicit.
/// Kernel items as runs of ids: those that one module, or one group of declarations, has itself brought into a session. It is a list,
/// leaves unopened, and every read of every kept file is looked up in one. So the names stand end to end in one piece of memory, each once, and the
/// linked without a build id, and for one whose headers do not hold together. It is the note
/// list ([`Stated::parsed_shows`]), so that a reader's file can be judged with the module unopened. In the order of
/// Load an artifact's BODY into `globals` through the kernel (antt-text's loader), its items
/// may describe only those. A row for an earlier item would overwrite what the tables say of that
/// module may bear too), under that row's own name. Held by the writer and the reader alike.
/// module sees it ([`ModuleExports::outside`]).
/// module's block, and the scope checker knows it by its bare name, which a definition of the
/// module's can name, keyed as reads are keyed and with the hash that such a read records now. A row's hash (a
/// module's source, and to its first `tickets` tickets.
/// named `GNU` of type 3 in a `PT_NOTE` segment. Three reads where the first such segment holds it:
/// names they are derived under (`crate::elab::derived`: `<sort>.NoConfusion`, `<sort>.ap_<c>`, …),
/// No two rows of a slice stand for one kernel item: a second row is refused, by the writer and
/// not fit.
/// notes: what an artifact keeps of the module's declaration reports (`--@ notes`), so that a run
/// nothing in a cache matches it and nothing it writes there is ever used: a host should run
/// nothing in the kernel is not written: `NotWritten::Unadmitted`, with the row's name.
/// Nothing is caught here: what unwinds out of a load (a kernel assertion on an item, a full term
/// of a [`HeadAlone`]. It is all that a run reads of a file while it builds the graph. It offers those of the lines
/// of a module whose refusals are kept.
/// of a valid artifact, and of a valid record, are admitted on the verdict of the run that wrote
/// Of each row that a `use` line brought, whether it may be looked up later ([`crate::scope::NotLookedUp`] has the rule). Without `any`, none may.
/// of it. From such a set a plug-in can go on through the rows that denote modules, so what those lead into is here too. (It cannot
/// Of the data declarations that `session` has loaded, for a check that may write them again ([`crate::carried`]).
/// of the item and whether it is a sealed constant (`Table::waiting`). That no
/// of the running executable ([`linker_build_id`]), so that no program linked
/// One `--@ asked` line: what a module's check asked of the project or of its host, with the answer. The file is used again only while the answer is the same.
/// One entry of a checked file's reads, or (`shown`) of the list of what its module shows, for [`Header::json`]. A [`crate::records::Read`] has one name and one
/// One of a module's declarations that has notes (remarks that are not errors), with those
/// only a line of the record of the runs under `--allow-holes` has. Then, in such a line, what no file holds: which of the module's declarations rest on a hole, and on which
/// or a table. `first`: the tables' length, where the other rows will be appended.
/// outside: [`crate::scope::ModuleRow::table`]). And `Plugin::build` resolves names, on the importer's behalf, against the export sets of the modules
/// own framing and antt-text's reader give the items they were encoded from
/// read: the interface, the digest, the body and its stated length. So all that can be had of this is its [`Head`].
/// record's (an interface read); for each constructor which other declarations share its name; and, for each view of its table,
/// record: the module gets no line. `Some(None)`: a run has nothing to say of the module.
/// rows fill `declared`, cells of names declared ahead, in that order, each taken out as it is filled
/// rows fill the cells `ahead` and the rest are appended from position `first` on.
/// Says that `module`, on one of the file's `import` or `saw` lines, has no file in this run.
/// says, and it is under the module's content hash ([`content_hash`]).
/// scope read); a definition's interface and body hashes, and its place among the module's definitions (format 28);
/// script: there a rule writes it into the crate `antt_source_stamp`.
/// sites are relative to byte `origin`. The kernel items it names must be installed already, be `module`'s own, and be
/// slice (everything it entered; origin 0); a declaration group is another (`crate::records`:
/// so where a head alone was read, such a question does not compile.
/// table of derived definitions. Call it before the items that come with `iface` are admitted: it
/// tell which build it is:"; `None` when it could ([`build_is_identified`]).
/// than the blocks that hold them. A file that has no such line, as a source-only mark has none, is given whole.
/// that a plug-in's module's own text imports (`Reach::get`): those of `exports` itself, each in the view that the plug-in's module has
/// that a run asks for by themselves, and the questions that go by the head alone. What goes by the rest of a file is asked of a `Header`, which only a whole file gives:
/// that is, whether it owns a namespace, and its marks; then the rows that denote modules; then what only a plug-in says.
/// that LOADS the module can still show them. The spans are bytes of the module's source; the messages are as
/// that order, each with the name, kind and site of its scope checker's entry. It reads the rows, the
/// that those views lead into ([`led_into`]; the `import` and `saw` lines). While all of them are as recorded, the same tables
/// the `reads` recorded reads that were asked still hold, so what the module saw of other modules is unchanged.
/// The artifact for a module, or why none. The bytes returned have been read back: the file's
/// The body of `d`, which came in by its statement as the item number `k` of `body`, the file of `module`, comes on the trust on which `d` came.
/// The build id among `notes`. Each note has the lengths of its name and its contents and its type, four bytes each,
/// The build's stamp alone, as `antt report` prints it (`antt.kernel_build`).
/// The caller owes [`note_what_came`] of the items that it gives.
/// The crates whose sources [`SOURCE_STAMP`] covers.
/// the definitions the body brings with no body, so that no assumption comes in unreported
/// The elaborator's row for `row`, of the module whose kernel names begin with `prefix`.
/// the elaborator's tables from the interface ([`Refused`] says how a failure leaves the table).
/// The entries of `names` ([`Header::json`]): the rows of the table of `module`, but for constructors.
/// The entries that a [`Shown`] has for one name.
/// The entry of `holds` ([`Header::json`]) for a row. `None`: it is a constructor's or a field's.
/// The fields of a [`ModuleSlice`] of which the content hash is made.
/// the file header, the table of program headers, the segment.
/// The file in which a cache keeps built-in modules as they were elaborated. Between a line that names the build and a checksum, each has a line with a key and two lengths, then the interface and the items,
/// the file or record reports as axioms or, in a run under `--allow-holes`, as standing in by their signatures.
/// The first half of [`open_by_need`] for a module that was to be opened when it is needed: the rest of its file is read here, and held to its head and to the module's text.
/// the format version, this crate's version, and the build's stamp ([`build_stamp`]), so that
/// The GNU build id of a 64-bit little-endian ELF file, in hex; `None` for any other file, for one
/// The grant under which what the cache holds enters a session (`antt_terms::trust`): the items
/// The hash of one view of a module's TABLE ([`ModuleExports`]: every row, or the `pub` rows) as a scope check
/// the hash that the file states for it among what the module shows. `rest`: what is wanted of the file's body. The other arguments are [`load`]'s. No group of the kernel's is open. After a refusal,
/// The head of a file that is never written ([`crate::session::CheckOptions::keeps_files`]): whoever writes parts reads its limits and extensions.
/// The head of an artifact that was read by itself ([`read_head`]), parsed. What stands after the `head` line was not
/// the head of its checked file, word for word: `notes`, `unused`, `warnings`; `handles`, by which a place that is a ticket is told; `axioms`; `rests-on`; `skipped`; and `holes`, which
/// The HEAD of the cached file at `path`: its bytes up to the end of its `--@ head` line, and no more of the file is read
/// The id of the row at place `i` of an interface object of `count` rows, when its first
/// The interface object of a SLICE of the tables — the globals `members` (in the order given), the
/// The items of `nodes`, each given with its place in the arena and what it mentions, in the order of [`module_items`].
/// the items the kernel knows by the rows' own names ([`row_answers`] and its neighbors).
/// The kernel items a module added, `own`, in an order a reader can admit them one by one: each after every item of the module
/// The key under which an entry of the axioms line keeps the axiom's `depends_on_axioms`.
/// The limits and the arena's room are taken apart with every field named and no `..`: whoever adds a field must say here whether a file states
/// the list is read: `piece` gives so many bytes from a place.
/// The list of what a module shows its readers ([`shows`]), as a run keeps it to look entries up in. A run keeps such a list for every module that it
/// The module or block of the table `t`, as files name it ([`rows::at_the_blank`]).
/// The module that declares the row `g`, whose stable name is `name`.
/// the module's content hash as the file states it ([`content_hash`]).
/// The name by which the kernel knows an item: a data declaration's is its first sort's ([`data_key`]).
/// The name of the first kernel item already in `g` for which `iface` has a row, or a
/// the one the kernel knows by the row's own name. An interface is bytes; what a later text means
/// the process's want of memory, to which no file is held.
/// the reader alike ([`row_answers`]).
/// The reports that the line `called` lists, each of which is to be one that belongs there.
/// The room of the term arena that the cache goes by: what the caller asked for, or the default. Under an address-space limit a session that asks for none gets less. That is
/// The rows of `exports` that denote globals, as [`shallow_exports_hash`] holds them: each row's spelling, then what a [`NameRow`] says of it.
/// The rows of the axioms that `line` lists, the value of the `axioms` line of a checked file's head, as [`Header::without_bodies`] reads it: their places held to `src`, the
/// The rows of the declarations that `line` lists, the value of the `holes` line of a checked file's head, as [`Header::without_bodies`] reads it.
/// The rows of the declarations that `line` lists, the value of the `skipped` line of a checked file's head, as [`Header::skipped_rows`] reads it; or what the record says in its place
/// The rows, by their stable names, of the lines through which the names in `iface` pass terms.
/// The running executable's build id, in hex: the linker's own hash of the file it wrote, kept in
/// The same for whoever goes through a named block's table: it has no file of its own to state its hash.
/// The scope checker's entry of one row of an interface object. `gid`: the id of the row at a place.
/// the session that elaborated the module printed them.
/// The signature of antt-text's `encode_with`.
/// The spelling, which no text can write, under which a view says what its module takes ([`Spelled::takes`]).
/// The table is taken apart with every field named and no `..`: whoever adds a field must say here whether the hash holds it, or why not.
/// The tables of OTHER modules that a view of a module's table leads into, each with whether it is that module's
/// The value of the axioms line for the reports `axioms`: each as a record's report is, and with the axioms that it rests on.
/// The way in for a whole list of what the cache holds. Loads `items`, kernel items of the module `module` in their binary form, into `session`, each
/// The whole `--@ notes` line of a checked file whose module has the notes `noted`, with its line break: what [`write`] writes. For a host's test that edits a checked
/// them, with no kernel check. Whoever checks with a cache has asked for that
/// then the name and the contents, each followed by padding up to an offset that is a multiple of `to`.
/// there is none to read, and what to do about it.
/// These items, whichever they are, each after every one of them that it mentions, in passes over their names. So the order is a
/// to date (`reaches`), the `head` and `digest` lines recomputed, all else as it was. Apart from the limits lines, this is
/// to read, a stamp of this one process. Computed once per process.
/// TRUST). Under `crates/`, tests aside, the grant is made here and nowhere else:
/// two builds never share artifacts: sharing would let one build's elaborator decide what
/// two rows stand for one item is the callers' to hold ([`OneRowEach`]).
/// value it displaced, in order (the caller takes the table's rows back, `Table::roll_back`, and
/// view by name is among the importer's reads ([`spelled`]; until format 32 every view that an importer had was recorded
/// What [`enter_tables`] enters and [`sites_fit`] holds against the text.
/// What [`enter_tables`] put into the four MAPS it touches, so that a caller entering one
/// What a file of the module would say: [`shows`], as a list and as bytes, the hash of the whole table, and the content hash.
/// What a loader wants of a file's body.
/// What a loader wants of a file's interface line.
/// What a module SHOWS its readers of its rows and items (format 26): one entry for each thing that a read of another
/// What a module's line says: what the head of its checked file gives, and `resting`, the ninth of [`Says`], which the caller has (empty: nothing rests on a hole). `head` is what
/// What a name passes, from its text.
/// What a reader of cached items does with a definition that has no body. `holed`: `None` where none is reported; else the
/// What a row of a module's table that denotes a global says, its spelling apart: all by which a reader of the table can tell it from
/// What a run says of a module without opening it, as the module's line in the record of what was judged keeps it (`crate::judged`). First the values of eight lines of
/// What an artifact records as the build that checked it, and what a reader requires to match:
/// What an export may be: of a row that is no record's field (a field takes no name in its
/// what checking the module again would write, and the next run can judge it apart from the session
/// What is said of a file of which antt-text's loader has refused items with `e`. `nothing_came`: none of those that it was given has come in; then a limit of this run's
/// What loading an artifact produced: the module's export set (for its importers' scope) and
/// What only a plug-in says of its module. What a use of its syntax builds is no recorded read of an
/// What stands behind the name on a `written` line.
/// What the `head` line of an artifact seals, which is every header line but the interface line: of a whole [`Header`], or
/// What the row `it` of a record or a field stands for, now that its item has entered.
/// What the view `t` of a module's table says of `spelling`. What only a plug-in says of its module (its syntax, its identity, what
/// what the view says of each spelling (format 32; [`Spelled`]). The file holds the
/// What the writer needs of one elaborated module: the slices of the session's tables it added.
/// What was read, [`LateFile::head`], and the file's length.
/// When `undo` is given, each insert into the three maps is recorded there ([`Undo`]).
/// Whether a member of a set of `module` may be looked up later ([`crate::elab::Members`]): it was admitted, is no constructor, and is another module's.
/// Whether a set may list the row `m`.
/// Whether a sort's table of derived definitions names the definitions the kernel knows by the
/// Whether a table row's NAME, its KIND and the KERNEL ITEM it stands for answer to one another,
/// Whether every declaration SITE an interface object carries (`globals[*].span`), moved to byte
/// Whether the first rows of an interface object are those of the names declared ahead, `ahead`, in
/// Whether this process could tell which build it is ([`build_stamp`]). When it could not,
/// Whether what the view `t` says of `spelling` ([`spelled`]) goes by a row that has not been looked up. Then the module's file says it.
/// Which build this process is, for the cache, and why it could not be told if it could not: a
/// which names the module whose file is at fault, what came stays, and the caller gives the session up.
/// which the kernel checks at each load. That both are what the texts gave is believed, as with any cached file. The key is a SHA-256 of the build, of what a host's added extensions state, and of the texts of the module and of those before it in the session.
/// Which view of its table the opening of a module gives.
/// whole table. A path may go on through a row that
/// Why a module gets no artifact (it stays source-only).
/// Why a run without `--allow-holes` has no artifact for a module whose cached file states holes
/// Why an artifact was not loaded.
/// Why this process could not tell which build it is, and what to do about it, after "antt cannot
/// without a cache, and say so (`antt` does).
const RESTS_ON_KEY: &str = "rests_on";
const SOURCE_STAMP: &str = antt_source_stamp::SOURCE_STAMP;
const SOURCE_STAMP: &str = env!("ANTT_SOURCE_STAMP");
const SOURCE_STAMP_CRATES: &str = antt_source_stamp::SOURCE_STAMP_CRATES;
const SOURCE_STAMP_CRATES: &str = env!("ANTT_SOURCE_STAMP_CRATES");
fn alike(a: &[u8], b: &[u8]) -> usize {
fn binder_of(rows::Binder { name, instance }: rows::Binder) -> ImplicitBinder {
fn binder_row(b: &ImplicitBinder) -> rows::Binder {
fn build_id_among(notes: &[u8], to: usize) -> Option<String> {
fn build_id_of(file: &mut (impl std::io::Read + std::io::Seek)) -> Option<String> {
fn build_stamp() -> &'static (String, Option<String>) {
fn cache_grant() -> antt_terms::trust::TrustedAdmission {
fn data_key(g: &Globals, x: DataId) -> &str {
fn declared_json(row: &Value) -> Option<Value> {
fn derived_answers(g: &Globals, sd: &crate::elab::derived::SortDerived) -> Result<(), String> {
fn entry_json(r: &crate::records::Read, shown: bool) -> Result<Value, String> {
fn entry_of(
fn export_answers(spelling: &str, gl: &Global) -> Result<(), String> {
fn fixity_of(f: rows::Fixity) -> crate::ast::Fixity {
fn fixity_row(f: &crate::ast::Fixity) -> rows::Fixity {
fn global_of(
fn global_row(g: &Globals, table: &Table, gl: &Global) -> Result<rows::Global, NotWritten> {
fn hash_exported_names(
fn hash_supplied(h: &mut antt_text::hash::Sha256, exports: &ModuleExports) {
fn interface(
fn is_built_in(module: &str) -> bool {
fn is_for_later(it: &rows::Member, module: &str) -> bool {
fn is_held(name: &str, g: &Globals) -> bool {
fn item_names<'g>(g: &'g Globals, items: &'g [ItemRef]) -> impl Iterator<Item = &'g str> + 'g {
fn kernel_parts(line: &str) -> Option<Value> {
fn kind_row(k: &GlobalKind, local: &impl Fn(GlobalId) -> usize) -> rows::Kind {
fn linker_build_id() -> Result<String, String> {
fn loaded_since<G: std::borrow::BorrowMut<Globals>>(
fn may_wait(rows: &rows::Rows, any: bool) -> Vec<bool> {
fn misfit(declared: &GlobalEntry, row: &GlobalEntry) -> Option<String> {
fn module_of_row<'n>(table: &'n Table, g: GlobalId, name: &'n str) -> &'n str {
fn modules_denoted(rows: &rows::Rows, seen: Seen) -> impl Iterator<Item = &str> {
fn moved(site: Option<crate::span::Relative>, origin: crate::span::Origin) -> Result<Span, String> {
fn names_json(interface: &Value, module: &str) -> Vec<Value> {
fn no_file_of(module: &str) -> String {
fn note_the_load<G: std::borrow::BorrowMut<Globals>>(
fn on_the_line(
fn ordered(
fn passes_held(table: &Table, g: &Globals, passes: &crate::ast::Passes) -> String {
fn passes_of(
fn passes_said(of: &ModuleExports, text: String) -> String {
fn row_answers(
fn row_entry(
fn row_id(i: usize, count: usize, ahead: &[GlobalId], first: usize) -> Result<GlobalId, String> {
fn row_site(gv: &Value, origin: crate::span::Origin) -> Result<Span, String> {
fn stands_for(g: &Globals, k: &KernelRef) -> Result<StandsFor, NotWritten> {
fn stated_name(t: &ModuleExports) -> std::borrow::Cow<'_, str> {
impl AskedOutside {
impl BuiltIn {
impl Default for ItemEncoder {
impl Drop for BuiltIn {
impl Head<'_> {
impl HeadAlone {
impl Header {
impl Header {
impl Header {
impl InterfaceRead {
impl LateFile {
impl NameRow {
impl NotedDecl {
impl OneRowEach {
impl Own {
impl OwnLines for Header {
impl ReadLate {
impl Shown {
impl ShownUnder<'_> {
impl Spelled {
impl std::fmt::Debug for ItemEncoder {
impl std::ops::Deref for Header {
impl std::ops::DerefMut for Header {
impl TakenApart {
impl Undo {
impl Validity {
impl<'a> Head<'a> {
impl<'h> HalfOpened<'h> {
mod header_tests {
mod json_tests {
pub const HOLED_FILE: &str = "its artifact states declarations with holes, admitted by their signatures, which only a run that allows holes takes";
pub enum AskedOutside {
pub enum NotWritten {
pub enum Refused {
pub enum Validity {
pub fn build_is_identified() -> bool {
pub fn build_unidentified_because() -> Option<&'static str> {
pub fn kernel_build() -> &'static str {
pub fn kernel_id() -> String {
pub fn led_into(exports: &ModuleExports) -> Vec<(&ModuleExports, bool)> {
pub fn made_under(limits: &antt_terms::store::Limits) -> MadeUnder {
pub fn notes_line(noted: &[NotedDecl]) -> String {
pub fn read_head(path: &std::path::Path) -> std::io::Result<Vec<u8>> {
pub fn refreshed(bytes: &[u8], reaches: &[String]) -> Option<Written> {
pub fn restated(bytes: &[u8], pairs: &[MadeUnder]) -> Option<Written> {
pub fn shallow_exports_hash(table: &Table, g: &Globals, t: &ModuleExports) -> String {
pub fn sites_fit(
pub fn spelled(table: &Table, g: &Globals, t: &ModuleExports, spelling: &str) -> Spelled {
pub fn write(
pub struct Head<'a>(&'a Header);
pub struct HeadAlone(Header);
pub struct Header {
pub struct ItemEncoder(pub EncodeItems);
pub struct Loaded {
pub struct ModuleSlice<'a> {
pub struct NameRow {
pub struct NotedDecl {
pub struct Own {
pub struct Shown {
pub struct Spelled {
pub struct Written {
pub type EncodeItems = fn(
pub use antt_bytes::reads::{OwnedRead, ReadRef, ReadsIn, named_read};
pub use antt_formats::envelope::{
pub use antt_formats::head::{MadeUnder, ReadsSection, SeenLine, Stated};
pub(crate) const ALL_OF_A_BLOCK: &str = "..";
pub(crate) const SAID: usize = 10;
pub(crate) const WHAT_IT_TAKES: &str = ".";
pub(crate) enum Seen {
pub(crate) fn arena_asked_for(
pub(crate) fn axioms_line(axioms: &[crate::session::DeclReport]) -> crate::records::ReportJson {
pub(crate) fn axioms_on(
pub(crate) fn binder_from_json(v: &Value) -> Option<ImplicitBinder> {
pub(crate) fn binder_json(b: &ImplicitBinder) -> Value {
pub(crate) fn bodyless(prefix: &str, holed: Option<&[String]>) -> antt_text::binary::Bodyless {
pub(crate) fn content_of(
pub(crate) fn enter_tables(
pub(crate) fn fits_declared(
pub(crate) fn fixity_json(f: &crate::ast::Fixity) -> Value {
pub(crate) fn fixity_of_json(v: &Value) -> Result<Option<crate::ast::Fixity>, String> {
pub(crate) fn give_on_trust(
pub(crate) fn holes_on(
pub(crate) fn home_of_row(table: &Table, g: GlobalId, name: &str) -> usize {
pub(crate) fn how_it_is_written(way: Option<&Spelling>) -> String {
pub(crate) fn in_name_only<'a>(
pub(crate) fn in_order(
pub(crate) fn interface_of(
pub(crate) fn is_not_looked_up(t: &ModuleExports, spelling: &str) -> bool {
pub(crate) fn item_name(g: &Globals, it: ItemRef) -> &str {
pub(crate) fn keep_the_signatures<G: std::borrow::BorrowMut<Globals>>(
pub(crate) fn late_modules_named(
pub(crate) fn lines_named(iface: &Value) -> impl Iterator<Item = &str> {
pub(crate) fn load(
pub(crate) fn may_be_listed(table: &Table, m: GlobalId) -> bool {
pub(crate) fn member_that_came(
pub(crate) fn module_items(
pub(crate) fn name_among(g: Installed<'_>, it: ItemRef) -> &str {
pub(crate) fn note_what_came(came: &[ItemRef], module: &str, globals: &Globals, table: &mut Table) {
pub(crate) fn open_by_need(
pub(crate) fn open_late(
pub(crate) fn refused_for(
pub(crate) fn row_that_waits(
pub(crate) fn said_by(
pub(crate) fn shown_under(
pub(crate) fn shows(g: &Globals, table: &Table, m: &Showing<'_>) -> Vec<crate::records::Read> {
pub(crate) fn skipped_on(
pub(crate) fn spellings(t: &ModuleExports) -> std::collections::BTreeSet<&str> {
pub(crate) fn stands_for_a_held_item<'i>(iface: &'i Value, g: &Globals) -> Option<&'i str> {
pub(crate) fn stated_spelling<'s>(t: &ModuleExports, it: &'s str) -> std::borrow::Cow<'s, str> {
pub(crate) fn take_on_trust<G: std::borrow::BorrowMut<Globals>>(
pub(crate) fn take_on_trust_unnoted<G: std::borrow::BorrowMut<Globals>>(
pub(crate) fn take_some_on_trust<G: std::borrow::BorrowMut<Globals>>(
pub(crate) fn warnings_of_json(val: &str) -> Option<Vec<crate::scope::HeaderWarning>> {
pub(crate) struct BuiltIn {
pub(crate) struct HalfOpened<'h> {
pub(crate) struct LateFile {
pub(crate) struct ReadLate(Header, TakenApart, (usize, Box<[u8]>), usize);
pub(crate) struct Showing<'a> {
pub(crate) struct ShownUnder<'s>(&'s [(u8, antt_text::hash::Digest)]);
pub(crate) struct TakenApart {
pub(crate) struct Undo {
pub(crate) type Says = [String; SAID];
pub(crate) use antt_bytes::reads::encode_reads;
pub(crate) use antt_formats::envelope::{
pub(crate) use antt_formats::head::{rested_on, stands_for_nothing};
struct InterfaceRead {
struct OneRowEach(Set<(u8, u32, u32)>);
struct ShownName {
type ByNeed<'h> = Option<(Seen, Option<&'h Shown>)>;
type Lines<'h> = Option<&'h dyn Fn(&str) -> bool>;
use antt_formats::envelope::{Lists, line_end};
use antt_formats::head::OwnLines;
use antt_formats::rows::{self, AsJson as _, Object, StandsFor};
use antt_terms::globals::{DataName, ItemRef};
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef};
use antt_text::atoms::Unmarked;
use antt_text::digest::Installed;
use antt_text::show::Spelling;
use crate::ast::{GlobalId, ImplicitBinder};
use crate::checksum::Xxh64;
use crate::elab::around::Row;
use crate::elab::determined::{How, Told};
use crate::elab::{BlockId, Global, KernelRef, ModulePrefix, Table};
use crate::hash::Set;
use crate::report::Note;
use crate::scope::{FileId, GlobalEntry, GlobalKind, GlobalTable, Import, ModuleExports, Site};
use crate::session::TacticCall;
use crate::span::Span;
use serde_json::{Value, json};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
