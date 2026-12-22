











































































                                    "a record refers to read {ix} but the read table has {} entries",
                                    tables.len()
                                )
                                fixity,
                                fixity,
                                format!(
                                index,
                                index,
                                opened,
                                opened,
                                public,
                                public,
                                record,
                                record: moved(record),
                            .clone(),
                            .get(ix)
                            .map_err(|e| format!("bad body line: {e}"))?,
                            .map_err(|e| format!("bad generation line: {e}"))?,
                            .map_err(|e| format!("bad records line: {e}"))?,
                            .ok_or_else(|| {
                            .parse::<u32>()
                            .parse::<usize>()
                            .parse::<usize>()
                            gl.name.rsplit('.').next().expect("a name").to_string()
                            k => k,
                            K::Con { sort } => K::Con { sort: moved(sort) },
                            K::Field {
                            let n = intern(&mut names, &mut name_ix, &rd.name);
                            reads.len() - 1
                            reads.push((rd.kind.tag(), n, &rd.hash));
                            } => K::Field {
                            })?
                            },
                        .map_err(|e| format!("a record's report is not JSON: {e}"))?,
                        .map_err(|e| format!("a record's rows are not JSON: {e}"))?,
                        _ => gl.name.clone(),
                        by_address.insert(address, ix);
                        crate::scope::GlobalKind::Field { .. } => {
                        format!("a read refers to name {n} but the name table has {nnames} entries")
                        ix
                        let e = scope.get(*g);
                        let ix = *read_ix.entry(rd).or_insert_with(|| {
                        let kind = match e.kind {
                        let mut site = e.site;
                        let name = e.name.clone();
                        site.span.end += 100;
                        site.span.start += 100;
                        table.declare(scope, GlobalEntry { name, kind, site })
                        tables
                        val.trim()
                        val.trim()
                        val.trim()
                        }
                        });
                        };
                    "M",
                    "M",
                    "M",
                    "M",
                    "M",
                    "record format {}, this build reads {FORMAT}",
                    "two records under key {}",
                    &g,
                    &g,
                    &g,
                    &g,
                    &g,
                    &mut Default::default(),
                    &mut Default::default(),
                    &mut Default::default(),
                    &mut Default::default(),
                    &mut Default::default(),
                    &mut scope,
                    &mut scope,
                    &mut scope,
                    &mut scope,
                    &mut scope,
                    &mut table,
                    &mut table,
                    &mut table,
                    &mut table,
                    &mut table,
                    )
                    )
                    );
                    );
                    .all(|d| d.status == crate::session::Status::Admitted)
                    .clone();
                    .collect()
                    .collect()
                    .collect()
                    .collect::<Vec<_>>()
                    .filter(|&ix| *reads[ix].2 == rd.hash)
                    .filter(|hit| *hit <= h.generation)
                    .filter_map(|g| g.get("scope_name").or_else(|| g.get("name"))?.as_str())
                    .filter_map(|g| g["scope_name"].as_str().or(g["name"].as_str()))
                    .get(n)
                    .is_ok()
                    .iter()
                    .map(|g| {
                    .map(|i| GlobalId(i as u32))
                    .ok()
                    .ok_or("a record last used after the pack's own generation")?;
                    .ok_or_else(|| {
                    .unwrap_or_else(|| {
                    // (a field is `f` to the scope checker, `R.f` in the elaborator's table)
                    _ => None,
                    at_byte(0),
                    at_byte(100),
                    at_byte(200),
                    at_byte(200),
                    at_byte(200),
                    body_len = Some(
                    break;
                    cells,
                    cells,
                    cells,
                    count = Some(
                    false,
                    false,
                    false,
                    false,
                    false,
                    FileId(0),
                    FileId(0),
                    FileId(0),
                    FileId(0),
                    FileId(0),
                    generation = Some(
                    GlobalId(start + copy.iter().position(|g| *g == o).expect("a row") as u32)
                    hash: Digest([i as u8; 32]),
                    items,
                    K::Field { record, .. } => Some(record),
                    key,
                    kind: [ReadKind::Scope, ReadKind::Iface, ReadKind::Body][i % 3],
                    kind: gl.kind,
                    last_hit,
                    let ix = r.uint()? as usize;
                    name: format!("M.x{i}").into(),
                    name: match gl.kind {
                    Pack::empty(module, library),
                    ReadKind::of_tag(tag).ok_or_else(|| format!("an unknown read kind {tag}"))?;
                    reads.push(
                    reads: reads.into(),
                    rec.key.to_hex()
                    report,
                    rows,
                    serde_json::from_str(r.str()?)
                    serde_json::from_str(r.str()?)
                    site: gl.site,
                    Some(format!("record pack unreadable: {e}")),
                    v.lines().next().unwrap_or("").trim()
                    Vec::new(),
                    Vec::new(),
                    })
                    });
                    })?
                    },
                "  {kind:<12} {} {}…\n",
                "a module or library name with a line break",
                "a pack of module {} (library {}), not {module} (library {library})",
                "a refused enter left rows listed as entered"
                "antt-records" => {}
                "at generation {} it is still kept",
                "body" => {
                "damaged: the header announces a body of {body_len} bytes, {} follow",
                "digest" => digest = Some(val.to_string()),
                "digest" if digest.is_some() => return Err("two digest lines".into()),
                "generation" => {
                "hit before every rewrite: kept"
                "kernel" => kernel = Some(val.to_string()),
                "library" => library = Some(val.to_string()),
                "M.",
                "module" => module = Some(val.to_string()),
                "records" => {
                "sites are origin-relative"
                "the body does not start with the record magic".into(),
                "the header says {} records, the body's count says {n}",
                "the mark is {g} generation(s) old"
                "written by build {}; this build is {build}",
                "{inside}"
                "{} stray byte(s) after the last record",
                "— g1 — mark: generation 0 (what the pack was loaded at by the run that wrote this record, or by the last run that reused it and rewrote the pack); items 6 bytes"
                &datas,
                &g,
                &members,
                &rd.hash.to_hex()[..12]
                &scope,
                &table,
                (before.0..before.0 + members.len())
                (copy[..copy.len() - 1].iter())
                (globals.iter())
                (rows.fit_declared(&scope, FileId(0), at_byte(200), &swapped, len)).unwrap_err();
                (rows.fit_declared(&scope, FileId(0), at_byte(300), &ids, len)).unwrap_err();
                )
                )
                )
                )
                )
                )));
                ),
                );
                );
                );
                *l = format!("--@ {key} {line}");
                ..record(k, 1)
                ..table.get(*copy.last().unwrap()).clone()
                .collect(),
                .collect();
                .derived_for
                .enter(
                .enter(
                .enter(
                .enter(
                .enter(
                .expect("a field");
                .expect("enter into declared cells");
                .expect("enter");
                .filter(|m| table.get(*m).site.file == FileId(0))
                .find_map(|r| match r.kind {
                .insert(sort, vec![crate::ast::Derived::Below]);
                .iter()
                .map(GlobalId)
                .map(|i| Read {
                .map_err(|_| "damaged: a header line that is not UTF-8".to_string())?
                .map_or(bytes.len(), |i| pos + i + 1);
                .ok_or_else(|| "other records".to_string())
                .position(|&b| b == b'\n')
                .sites_fit(at_byte(0), &|s| holds(&other, s))
                .split_once(' ')
                .trim_end_matches('\n');
                .unwrap_err();
                .unwrap_err();
                .unwrap_err();
                .unwrap_err();
                .unwrap_or((&line[4..], ""));
                // (a record's field is `f` to the scope checker and `R.f` in the elaborator's table)
                // (an owner is the copy's own)
                // (those filled, oldest first, then those it had not come to)
                100 + 76,
                antt_text::names::stated(&rd.name),
                at_byte(0),
                bytes.len() - pos
                bytes.len() - r.pos
                cells.extend(declared);
                cells.iter().map(crate::elab::Unfilled::id).collect()
                ch.decls
                continue;
                data: antt_terms::syntax::DataId(3),
                entered.rows,
                Err((e, cells))
                exports,
                false,
                for _ in 0..nreads {
                format!("the pack does not read back as the records it was made from ({what})"),
                format!("{:?}", table.derived),
                format!("{:?}", table.derived),
                g - 1
                g > REFRESH_AFTER,
                gs.iter()
                h.count
                h.kernel
                h.module, h.library
                inside.contains("\"R\"") && inside.contains("[7,8]"),
                ixs.push(ix);
                kernel: crate::elab::KernelRef::Unadmitted,
                last_hit,
                let address = (rd.name.as_ptr().addr(), rd.kind);
                let hash = Digest(r.hash()?);
                let items = ItemBlob(r.bytes()?.to_vec());
                let ix = known
                let key = RecordKey(r.hash()?);
                let kind =
                let known = by_address.get(&address).copied();
                let last_hit = u32::try_from(r.uint()?)
                let moved = |o: GlobalId| {
                let mut cells = table.roll_back(mark);
                let mut reads = Vec::with_capacity(nreads.min(bytes.len() - r.pos).min(1 << 16));
                let n = r.uint()? as usize;
                let name = names
                let nreads = r.uint()? as usize;
                let report = ReportJson(
                let rows = Rows(
                let start = table.len() as u32;
                let tag = r.take(1)?[0];
                look.marks_due(),
                mark,
                name: "other".into(),
                names.len() - 1
                names.push(n);
                names.push(r.str()?.into());
                None => "not an antt record pack".into(),
                Ok(Record {
                other => return Err(format!("unknown header key {other}")),
                Pack::empty(module, library),
                put_uint(&mut body, *ix as u64);
                q.get(&RecordKey([1; 32])).is_some(),
                q.peek(&RecordKey([2; 32])).is_some(),
                reads.push(Read { kind, name, hash });
                return (
                return (Pack::empty(module, library), Some("no record pack".into()));
                return Err(damaged(format!(
                rows.0["globals"].as_array().map(Vec::len),
                rows.fit_declared(&scope, FileId(0), at_byte(200), &ids, len)
                rows: table.entered_since(mark).to_vec(),
                scope.derived_for.clone()
                scope.derived_for.clone()
                scope.derived_for.clone(),
                scope.derived_for.clone(),
                scope.entries.len(),
                scope.entries.len(),
                scope.push(GlobalEntry {
                scope_globals.cut_back(scope_first);
                self.index.insert(moved.key, i);
                self.index.insert(record.key, self.records.len());
                self.records.push(record);
                serde_json::json!({"globals": [{"name": format!("g{k}")}], "exports": [], "derived": []}),
                Some(format!("record pack unusable: {why}")),
                Some(members.len())
                Some(v) => format!(
                sort: 0,
                std::fs::create_dir_all(dir)?;
                std::io::ErrorKind::InvalidData,
                table.derived.keys().cloned().collect::<Vec<_>>(),
                table.derived.keys().cloned().collect::<Vec<_>>(),
                table.fields.clone(),
                table.fields.clone(),
                table.fields.clone(),
                table.fields.clone(),
                table.len(),
                table.len(),
                table.mark(),
                table.rows().last().unwrap().1.site.span.start,
                undo.rollback(table, scope_globals);
                Vec::with_capacity(nnames.min(bytes.len() - r.pos).min(1 << 16));
                Vec::with_capacity(nreads.min((bytes.len() - r.pos) / 34).min(1 << 16));
                }
                }
                }
                }
                })
                })
                })
                });
                };
            "--@ antt-records {FORMAT}\n--@ kernel {}\n--@ module {}\n--@ library {}\n--@ generation {}\n--@ records {}\n",
            "a second record with the same reads costs {per_extra} bytes"
            "an empty pack lists its header only"
            "antt-records-{}-{name}.decls.oantt",
            "dropped by the rewrite to generation {}",
            "record {}… — {} — mark: generation {} (what the pack was loaded at by the run that wrote this record, or by the last run that reused it and rewrote the pack); items {} bytes, rows {} bytes, report {} bytes; reads: {}\n",
            "the one record's one read is read 0"
            "{:?}",
            "{listing}"
            "{listing}"
            "{}",
            "{}",
            "{}",
            &mut declared,
            &r.key.to_hex()[..16],
            &self.0,
            &|_| None,
            (
            (
            (3, 0),
            (None, None, false, None),
            (RecordId(0), 0),
            (RecordId(5), 1),
            )
            ) && listing.contains("reads: 1\n"),
            )));
            )));
            )),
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
            *ix.entry(n).or_insert_with(|| {
            ..*self.get(key)?
            ..record(1, 1)
            .as_array()
            .checked_add(1)
            .collect()
            .collect();
            .expect("body line");
            .expect("body line");
            .expect("rows");
            .generation
            .map(|(i, r)| (r.key, i))
            .map(|globals| {
            .map(|gs| {
            .map(|g| (scope_globals.get(g).name.as_str(), g))
            .map_err(damaged)?;
            .ok_or_else(|| std::io::Error::other("generation counter exhausted"))?;
            .position(|w| w == b"--@ body ")
            .position(|w| w == b"--@ body ")
            .push(((3, 0), table.derived.insert((3, 0), sd("fresh"))));
            .unwrap_or_default()
            .unwrap_or_default();
            .windows(9)
            .windows(9)
            // (a copy, so that the reuse is not written down)
            // (Table::derived is restored too, though re-entering the same kernel items gives
            // a declared name that is not the rows' next is a misfit, said before anything is
            // a field's owner is the copy's own record, declared ahead
            // a module with a record (a Table::fields entry), a data type (Table::derived
            // a scope table in step with the elaborator's (names, kinds and sites are all the
            // and entered
            // and the undamaged rows enter (a second copy of the group's globals, here)
            // before anything of a record enters ([`Rows::sites_fit`])
            // character stands across the end of `R`'s site (bytes 7..8): what an install asks
            // entered, the field's Table::fields insert among them: the refusal must undo it
            // entries) and a definition
            // it equal values, so of that this test cannot tell. What the scope checker's table is told of
            // NAMES DECLARED AHEAD. The same rows once more, at another origin: all their names but
            // past its end they are not, nor in a text of the same length where a two-byte
            // refused at the end (the damaged export entry again): the cells come back, all of
            // rows fill the declared cells, and the last, as a generated row is, is appended
            // so is another site
            // the data type's derived definitions it can tell: that table was told nothing before.)
            // the last declared first, as a group's own are, then another name's row entered. The
            // the rows' declaration sites are positions of the text they were taken from; moved
            // the same rows with a damaged EXPORT entry — read last, after every global was
            // them, in order, and empty, and the appended row is gone
            // touched, and a refusal, not a wrong row, if it is not asked
            // writer reads of it)
            ap: Default::default(),
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(!q.marks_due(), "its mark is one generation old at most");
            assert!(!q.marks_due(), "nothing reused yet");
            assert!(err.contains("999") && cells.is_empty(), "{err}");
            assert!(err.contains("999"), "{err}");
            assert!(ids.iter().all(|g| table.filled(*g).is_none()));
            assert!(look.get(&RecordKey([1; 32])).is_some());
            assert!(misfit.contains("the record has the row of `R`"), "{misfit}");
            assert!(moved.contains("at bytes"), "{moved}");
            assert!(past.unwrap_err().contains("is no range of the source text"));
            assert!(q.get(&RecordKey([2; 32])).is_some());
            assert!(q.get(&RecordKey([k; 32])).is_some());
            assert!(rows.sites_fit(at_byte(0), &|s| holds(src, s)).is_ok());
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!((other.len(), &other[7..9]), (src.len(), "λ"));
            assert_eq!((table.len(), scope.entries.len()), (len + 1, len + 1));
            assert_eq!((table.len(), scope.entries.len()), (len, len));
            assert_eq!(after, before, "a refused enter left the tables changed");
            assert_eq!(entered.names(&scope).last().map(|(n, _)| *n), Some("x"));
            assert_eq!(entered.rows, [&ids[..], &[appended]].concat());
            assert_eq!(err, misfit);
            assert_eq!(field, ids[0]);
            assert_eq!(ids_of(&cells), ids);
            assert_eq!(ids_of(&cells), swapped);
            assert_eq!(q.generation(), g);
            assert_eq!(q.generation(), g);
            assert_eq!(table.entered_since(mark), entered.rows);
            assert_eq!(table.get(appended).name, "x");
            bad["exports"] = serde_json::json!([{"spelling": "x", "global": 999, "fixity": null}]);
            before
            before
            below: None,
            below_ty: None,
            belows: None,
            body.extend_from_slice(&hash.0);
            body.extend_from_slice(&r.key.0);
            body.push(*tag);
            body_start + good[body_start..].iter().position(|&c| c == b'\n').unwrap() + 1;
            body_start: pos,
            bytes = b.to_vec();
            bytes,
            cells.swap(0, 1);
            count: count.ok_or("no records line")?,
            crate::artifact::kernel_id(),
            crate::atomic_write::write_atomic(path, bytes)
            datas,
            diag: None,
            discrete: None,
            err(&b)
            err(&b)
            err(&b)
            err(&b).contains("after the pack's own generation"),
            err(&b).contains("refers to name 5 but the name table has 1"),
            err(&b).contains("refers to read 9 but the read table has 1"),
            Err(e) => {
            Err(e) => {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            err(newer.as_bytes()),
            Err(what) => Err(std::io::Error::new(
            Err(why) => (
            file,
            for (_, gl) in table.rows() {
            for _ in 0..nnames {
            for _ in 0..nreads {
            for ix in ixs {
            for rd in &*r.reads {
            format!("record format {}, this build reads {FORMAT}", FORMAT + 1)
            format!("{:?}", table.derived),
            g,
            g,
            generation: 0,
            generation: generation.ok_or("no generation line")?,
            generation: h.generation,
            given: 0,
            given: records.len(),
            good[first_index_at], 0,
            if index.insert(rec.key, i).is_some() {
            if l.starts_with(&format!("--@ {key} ")) {
            if let Some(dir) = path.parent() {
            if let Some(moved) = self.records.get(i) {
            if names.is_empty() { "(no names)".to_string() } else { stated(&names).join(", ") },
            if self.index.contains_key(&r.key) {
            index,
            index,
            index: Map::new(),
            is_set: None,
            items: ItemBlob(b"second".to_vec()),
            items: ItemBlob(vec![b'A', b'T', b'B', b'1', k]),
            items: ItemBlob(Vec::new()),
            ix: &mut TextMap<&'a str, usize>,
            kappa: k.to_string(),
            KEEP_GENERATIONS + 1
            kernel: kernel.ok_or("no kernel line")?,
            key: RecordKey([k; 32]),
            last_hit: 0,
            lent: Set::default(),
            lent: Set::default(),
            let (err, cells) = rows
            let (err, cells) = Rows(bad)
            let (err, cells) = Rows(bad.clone())
            let (g, mut table) = (ch.globals, ch.table);
            let (key, val) = line["--@ ".len()..]
            let (mut look, _) = Pack::read(&path, "M", "std");
            let (mut q, _) = Pack::read(&path, "M", "std");
            let (mut q, _) = Pack::read(&path, "M", "std");
            let (swapped, len) = (ids_of(&cells), table.len());
            let after = (
            let appended = GlobalId(len as u32);
            let at_byte = |byte: u32| crate::span::Origin { byte, ticket: 0 };
            let bad = bad;
            let before = (
            let cells = declare(&mut table, &mut scope);
            let ch = crate::session::check_with(src, "M", &mut resolve, opts);
            let copy = entered.rows.clone();
            let datas = vec![antt_terms::syntax::DataId(g.datas().len() as u32 - 1)];
            let declare = |table: &mut crate::elab::Table, scope: &mut GlobalTable| -> Vec<_> {
            let end = bytes[pos..]
            let entered = rows
            let entered = rows
            let field = (ids.iter().map(|g| table.get(*g)))
            let got = String::from_utf8_lossy(&bytes[..bytes.len().min(40)]);
            let holds = |text: &str, s: crate::span::Span| s.holds_in(text);
            let ids: Vec<GlobalId> = cells.iter().map(crate::elab::Unfilled::id).collect();
            let ids_of = |cells: &[crate::elab::Unfilled]| -> Vec<GlobalId> {
            let inside = rows
            let kind = rd.kind.word();
            let len = table.len();
            let line = std::str::from_utf8(&bytes[pos..end])
            let mark = table.mark();
            let members: Vec<GlobalId> = (0..table.len() as u32)
            let misfit =
            let moved =
            let mut bad = rows.0.clone();
            let mut cells = declare(&mut table, &mut scope);
            let mut ixs = Vec::with_capacity(r.reads.len());
            let mut names: Vec<Arc<str>> =
            let mut q = Pack::empty("M", "std");
            let mut reads: Vec<Read> =
            let mut resolve = crate::session::NoModules;
            let mut scope = GlobalTable::default();
            let nnames = r.uint()? as usize;
            let nreads = r.uint()? as usize;
            let opts = crate::session::CheckOptions::on(stack);
            let other = crate::elab::Global {
            let other = src.replacen("R ", "λ", 1);
            let past = rows.sites_fit(at_byte(src.len() as u32), &|s| holds(src, s));
            let rec = (|| -> Result<Record, String> {
            let rows = Rows::of_group(
            let same = back.generation == self.generation && back.records == self.records;
            let src = "record R : Type 1 where\n  f : Type 0\n\ndata D : Type 0 where\n  c : D\n\nabbrev x : Type 1\nx = Type 0\n";
            let was = scope
            let why = "a row of the record stands for nothing in the kernel, or one of a refusal's for something";
            level_names: Vec::new(),
            library: h.library.clone(),
            library: library.ok_or("no library line")?,
            library: library.to_string(),
            listing.contains(
            listing.contains("— g2 —") && listing.contains("reads: 0\n"),
            made: Set::default(),
            made: Set::default(),
            marks_due: false,
            marks_due: false,
            match key {
            members,
            module,
            module: h.module.clone(),
            module: module.ok_or("no module line")?,
            module: module.to_string(),
            mut body_len,
            mut count,
            mut digest,
            mut generation,
            mut kernel,
            mut library,
            mut module,
            n: &'a str,
            names: &mut Vec<&'a str>,
            no_confusion: None,
            no_confusion_fn: None,
            None => Err("no digest line".into()),
            None => {
            None,
            Ok(())
            Ok(()) => put(&bytes),
            Ok(b) => b,
            Ok(exports) => Ok(Entered {
            Ok(p) => (p, None),
            Ok(reads)
            origin,
            origin,
            out.push_str(&format!(
            p.index.insert(RecordKey([k; 32]), p.records.len());
            p.records.push(Record {
            Pack::decode(&foreign).err()
            Pack::decode(&foreign).is_ok(),
            per_extra < 32 + 1 + 1 + 3 + 8 + 80 + 60,
            per_record.push(ixs);
            pos = end;
            pos: h.body_start,
            prefix,
            print(&bytes).unwrap().ends_with("--@ body 7\n"),
            put_bytes(&mut body, &r.items.0);
            put_str(&mut body, &r.report.0.to_string());
            put_str(&mut body, &r.rows.0.to_string());
            put_str(&mut body, n);
            put_uint(&mut body, *n as u64);
            put_uint(&mut body, ixs.len() as u64);
            put_uint(&mut body, u64::from(r.last_hit));
            q.encode().len()
            q.installed(&RecordKey([k; 32]));
            q.peek(&RecordKey([2; 32])).is_none(),
            q.put(record(1, 3));
            q.save(&path).unwrap();
            q.save(&path).unwrap();
            r.items.0.len(),
            r.last_hit = self.generation;
            r.last_hit,
            r.reads.len(),
            r.report.0.to_string().len(),
            r.rows.0.to_string().len(),
            reads: (0..reads)
            reads: Arc::new([]),
            rec: None,
            records,
            records.len()
            records.push(rec);
            records: Vec::new(),
            refused,
            report: ReportJson(serde_json::json!({"name": format!("g{k}"), "status": "admitted"})),
            report: ReportJson(serde_json::Value::Null),
            return Err((why.to_string(), declared.into()));
            return Err(damaged(
            return Err(damaged(format!(
            return Err(damaged(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(match got.strip_prefix("--@ antt-records ") {
            return Err(std::io::Error::other(
            return Err(why);
            return false;
            rows: Rows(
            rows: Rows(serde_json::Value::Null),
            same.then_some(())
            scope.derived_for.clone(),
            scope_globals,
            scope_globals,
            self.generation = loaded_at;
            self.generation,
            self.given += 1;
            self.index.insert(own, i);
            self.index.insert(r.key, self.records.len());
            self.lent.insert(r.key);
            self.library,
            self.module,
            self.records.push(r);
            self.records.swap_remove(i);
            self.records[i].key = own;
            self.used.insert(own);
            Some(&i) => self.records[i] = record,
            Some(&mut undo),
            Some(_) => Err("damaged: the file no longer matches its digest line".into()),
            Some(d) if d == crate::artifact::digest_of(bytes) => Ok(header),
            sort: antt_terms::syntax::SortRef {
            std::process::id()
            table,
            table,
            table.derived.insert((3, 0), sd("displacing the fresh one")),
            table.enter_row(&mut scope, other);
            table.fields.clone(),
            table.fields.insert((RecordId(0), 0), GlobalId(70)),
            table.fields.insert((RecordId(5), 1), GlobalId(71)),
            tails: Default::default(),
            undo.derived_for.push((sort, was));
            use crate::scope::GlobalKind as K;
            used: Set::default(),
            used: Set::default(),
            }
            }
            }
            }
            }
            }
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
            })()
            }),
            });
            });
            },
            };
            };
            };
        !self.used.is_empty() && self.records.len() - self.lent.len() > 2 * self.used.len()
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self.module
        &self.records
        (1..=3).for_each(|k| p.put(record(k, 2)));
        (1..=5).for_each(|k| p.put(record(k, 0)));
        (1..=6).for_each(|k| p.put(record(k, 0)));
        (names.iter().map(|n| antt_text::names::stated(n.as_ref()))).collect()
        (of, self.made.sorted().copied().collect())
        (scope.derived_for).insert(GlobalId(1), vec![crate::ast::Derived::Diag]);
        (self.0.extract_if(.., |p| p.module == module)).for_each(|p| joined.borrow_from(p));
        (self.0.get("globals").and_then(serde_json::Value::as_array))
        (self.records).retain(|r| r.last_hit >= oldest && !lent.contains(&r.key));
        (self.used.sorted()).for_each(|key| left.put(self.records[self.index[key]].clone()));
        )
        ) -> usize {
        ) = (None, None, None, None, None, None, None);
        ) {
        ))
        ));
        ));
        ));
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
        .map(Rows)
        .map_err(damaged)?;
        .unwrap();
        // (0 + KEEP_GENERATIONS) and dropped by the rewrite to 21
        // (a mark past the next generation, which the reader refuses)
        // (capacities are bounded by what the bytes can actually hold, not by the counts they claim)
        // (generation 3, so that `get` moves the mark from 0 to 3)
        // (nearly always a name recurs behind the same `Arc`, and then its text is not hashed)
        // (no table: the scope checker works the file's table out again from the names that an install binds, as
        // (the body: magic, a one-name table — count, then "M.x0" as length + bytes —, then the
        // (the rows of a `refused` group stand for nothing in the kernel, and no other record has such a row)
        // `digest_of` skips that one line when checking
        // a pre-existing entry in each map that the logged inserts displace, and a fresh key each
        // a record used after the pack's own generation (record 1 was put at generation 3)
        // a rewrite writes down every mark the run moved, and the pack asks for nothing more
        // absent
        // ages; record 1 is only looked at
        // An install admits a record's items as the pack hands them
        // an unknown read kind (tag 4 is reserved): flip the one read-table entry's tag, re-digest
        // another library's
        // another module's
        // back insert by insert, and a success costs only the log, an entry per map insert
        // back under its key, so no file is written that does not parse back to these records.
        // body, and is written as the last header line before the `--@ body` line; artifact.rs's
        // both marks say generation 0. Record 2 is reused before every rewrite, so that the pack
        // both written at generation 0 (the first save makes the pack generation 1); record 1
        // count is only a claim until the bytes bear it out)
        // cut short
        // each further record costs its key, hit, count, 3 indices, items, rows, report — no read text
        // each listing its reads as indices into the read table
        // index, hash) — most reads of a module recur in most of its groups —, then the records,
        // is reused before every rewrite, record 2 never: it is kept through generation 20
        // it does for an elaborated group)
        // not a pack at all; a newer format
        // one flipped body byte
        // per record three one-byte indices — against format 1's 3 × (tag + name + hash) each
        // READ index past the read table (record 1: key, last hit, count 1, then the index — the
        // read table entry is tag + index + 32-byte hash, the record count one byte)
        // read table's count and its first entry's tag)
        // reported as that, whatever else its header holds
        // the declarations the record holds, by the names its rows enter
        // the digest is the checksum streamed over the header so far, the body-length line and the
        // the first line names the format, so that a pack of another format (or an artifact) is
        // the name table, then the read table (preallocation capped, as for the records below: a
        // the other edge: one more than twice
        // the read's NAME index past the name table (the byte after its tag), and the record's
        // the same pack as another build wrote it: intact, decodable, not usable here
        // the tables first: every distinct NAME once, then every distinct READ once as (tag, name
        // three records with the same three reads: one name table of 3, one read table of 3, and
        // two records under one key
        // what the reader inserts into the three maps is logged, not copied: a refusal is taken
        ahead: &[crate::ast::GlobalId],
        antt_terms::with_large_stack(|stack| {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!p.overgrown(), "the run made all six");
        assert!(!q.marks_due());
        assert!(!q.marks_due(), "renewed");
        assert!(!q.overgrown(), "a run that uses nothing is no judge");
        assert!(!q.overgrown(), "three of six: twice, not more than twice");
        assert!(after_a_failure.peek(&RecordKey([2; 32])).is_some());
        assert!(after_a_failure.peek(&RecordKey([3; 32])).is_none());
        assert!(err(&b).contains("two records under key"), "{}", err(&b));
        assert!(err(&b).contains("unknown read kind 4"), "{}", err(&b));
        assert!(lent.lend(&key(9)).is_none());
        assert!(note.contains("written by build antt-checked-0/0.0.0/some-other-build"));
        assert!(note.ends_with(&crate::artifact::kernel_id()), "{note}");
        assert!(note.is_none() && q.is_empty() && q.generation() == 1);
        assert!(note.unwrap().contains("damaged"));
        assert!(note.unwrap().contains("digest"));
        assert!(Pack::decode(&good).is_ok());
        assert!(Pack::read(&path, "M", "std").1.unwrap().contains("library"));
        assert!(q.get(&RecordKey([1; 32])).is_some());
        assert!(q.get(&RecordKey([1; 32])).is_some());
        assert!(q.is_empty() && note.as_deref() == Some("no record pack"));
        assert!(q.is_empty() && note.unwrap().contains("not Core.Other"));
        assert!(q.is_empty());
        assert!(q.is_empty(), "{note:?}");
        assert!(q.marks_due());
        assert!(q.overgrown(), "one of six");
        assert!(q.overgrown(), "two of five");
        assert!(q.overgrown(), "two of six");
        assert!(q.peek(&RecordKey([1; 32])).is_some());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((out.last_hit, &out), (3, &seen));
        assert_eq!(after_a_failure.generation(), late + 1);
        assert_eq!(after_a_failure.generation(), late);
        assert_eq!(after_a_failure.len(), 3, "record 3 was too old");
        assert_eq!(after_a_failure.records(), straight.records());
        assert_eq!(bytes_of(&mut after_a_failure), bytes_of(&mut straight));
        assert_eq!(err(b"--@ antt-checked 9\n"), "not an antt record pack");
        assert_eq!(failed.unwrap_err().to_string(), "the disk is full");
        assert_eq!(good[tag_at], ReadKind::Scope.tag());
        assert_eq!(keys_in(&straight.encode()), [1, 2, 4]);
        assert_eq!(lent.records(), looked_at.records());
        assert_eq!(note, None);
        assert_eq!(p.generation(), late);
        assert_eq!(p.len(), 2, "a second put under one key replaces");
        assert_eq!(q.generation(), 1);
        assert_eq!(q.peek(&RecordKey([1; 32])).unwrap().items.0, b"second");
        assert_eq!(q.records(), p.records());
        assert_eq!(q.records(), p.records());
        assert_eq!(q.records()[2].reads.len(), 3);
        assert_eq!(refused.unwrap_err().kind(), std::io::ErrorKind::InvalidData);
        assert_ne!(
        b[first_index_at] = 9;
        b[tag_at + 1] = 5;
        b[tag_at] = 4;
        body.extend_from_slice(MAGIC);
        bytes
        bytes[last] ^= 1;
        crate::artifact::fits_declared(&self.0, scope_globals, file, origin, ahead, first)
        crate::artifact::interface_of(
        crate::artifact::sites_fit(&self.0, origin, holds)
        crate::artifact::stands_for_a_held_item(&self.0, g)
        datas: &[antt_terms::syntax::DataId],
        declared: Vec<crate::elab::Unfilled>,
        Digest(self.0).to_hex()
        file: crate::scope::FileId,
        file: crate::scope::FileId,
        first: usize,
        fn intern<'a>(
        for (i, rec) in records.iter().enumerate() {
        for (k, last_hit) in [(3, 0), (4, p.generation)] {
        for (r, ixs) in records.iter().zip(&per_record) {
        for (tag, n, hash) in &reads {
        for _ in 0..n {
        for g in 1..=REFRESH_AFTER + 1 {
        for g in 2..=KEEP_GENERATIONS + 1 {
        for l in &mut head {
        for mut r in other.records {
        for n in &names {
        for r in records {
        for rd in &*r.reads {
        for sort in [GlobalId(1), GlobalId(2)] {
        g: &antt_terms::Globals,
        g: &antt_terms::Globals,
        h.update(&body);
        h.update(head.as_bytes());
        h.update(tail.as_bytes());
        head.push(format!("--@ digest {digest}"));
        head.push_str(&format!("--@ digest {digest}\n"));
        head.retain(|l| !l.starts_with("--@ digest "));
        holds: &dyn Fn(crate::span::Span) -> bool,
        if !bytes.starts_with(first_line.as_bytes()) {
        if !self.lent.remove(found) {
        if (self.0["globals"].as_array()).is_some_and(|rows| rows.iter().any(amiss)) {
        if bytes.len() - pos != body_len {
        if h.kernel != build {
        if h.module != module || h.library != library {
        if let Err(why) = written {
        if let Some(i) = self.index.remove(found) {
        if let Some(i) = self.index.remove(key) {
        if n != h.count {
        if r.pos != bytes.len() {
        if r.take(4).map_err(damaged)? != MAGIC {
        if self.module.contains('\n') || self.library.contains('\n') {
        if self.used.remove(found) {
        index: &mut crate::incr::NameIndex,
        joined
        lent.take_back(out);
        let (
        let (_, note) = Pack::read(&path, "Core.Path", "std");
        let (mark, scope_first) = (table.mark(), scope_globals.len());
        let (mut lent, _) = Pack::decode(&bytes).unwrap();
        let (mut looked_at, _) = Pack::decode(&bytes).unwrap();
        let (mut q, _) = Pack::read(&path, "M", "std");
        let (mut q, _) = Pack::read(&path, "M", "std");
        let (mut q, _) = Pack::read(&path, "M", "std");
        let (mut q, _) = Pack::read(&path, "M", "std");
        let (mut straight, mut after_a_failure) = (aged(), aged());
        let (pack, _) = Pack::decode(bytes).unwrap();
        let (q, _) = Pack::decode(&p.encode()).unwrap();
        let (q, _) = Pack::read(&path, "M", "std");
        let (q, note) = Pack::read(&path, "Core.Other", "std");
        let (q, note) = Pack::read(&path, "Core.Path", "std");
        let (q, note) = Pack::read(&path, "Core.Path", "std");
        let (q, note) = Pack::read(&path, "Core.Path", "std");
        let (q, note) = Pack::read(&path, "M", "std");
        let (q, note) = Pack::read(&path, "M", "std");
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(&path);
        let _ = std::fs::remove_file(&path);
        let age = self.generation.saturating_sub(self.records[i].last_hit);
        let amiss = |row: &serde_json::Value| crate::artifact::stands_for_nothing(row) != refused;
        let b = q.encode();
        let b = rewritten(&b, "generation", "3");
        let b = rewritten(&b, "generation", "3");
        let b = rewritten(&b, "generation", "3");
        let b = rewritten(&good, "generation", "2");
        let before = (
        let body_len = body_len.ok_or("damaged: the header ends before its body line")?;
        let body_start =
        let body_start = good
        let build = crate::artifact::kernel_id();
        let bytes = left.encode();
        let bytes = match read {
        let bytes = rewritten(&p.encode(), "generation", "3");
        let bytes = self.encode();
        let bytes = std::fs::read(&path).unwrap();
        let damaged = |e: String| format!("damaged: {e}");
        let digest = crate::artifact::digest_of(&without);
        let digest = crate::artifact::written(h);
        let err = |b: &[u8]| Pack::decode(b).err().unwrap_or_default();
        let failed = after_a_failure.save_by(|_| Err(std::io::Error::other("the disk is full")));
        let first_index_at = tag_at + 1 + 1 + 32 + 1 + 32 + 1 + 1;
        let first_line = format!("--@ antt-records {FORMAT}\n");
        let foreign = rewritten(&bytes, "kernel", "antt-checked-0/0.0.0/some-other-build");
        let generation = self
        let good = p.encode();
        let h = PackHeader::parse(bytes)?;
        let h = PackHeader::parse(bytes)?;
        let header = PackHeader {
        let header_end = bytes
        let i = *self.index.get(key)?;
        let i = self.index[&record.key];
        let kept = Record {
        let last = bytes.len() - 1;
        let late = p.generation();
        let late = straight.generation();
        let lent = std::mem::take(&mut self.lent);
        let listing = print(&std::fs::read(&path).unwrap()).unwrap();
        let loaded_at = std::mem::replace(&mut self.generation, generation);
        let mut b = good.clone();
        let mut b = good.clone();
        let mut b = good.clone();
        let mut body: Vec<u8> = Vec::new();
        let mut by_address: Map<(usize, ReadKind), usize> = Map::default();
        let mut bytes = std::fs::read(&path).unwrap();
        let mut bytes = Vec::new();
        let mut declared: std::collections::VecDeque<_> = declared.into();
        let mut h = crate::checksum::Xxh64::new();
        let mut head = format!(
        let mut head: Vec<String> = text.lines().map(str::to_string).collect();
        let mut index = Map::with_capacity(records.len());
        let mut joined = Pack::empty(module, "");
        let mut left = self.emptied();
        let mut name_ix: TextMap<&str, usize> = TextMap::default();
        let mut names: Vec<&str> = Vec::new();
        let mut out = Vec::with_capacity(head.len() + tail.len() + body.len());
        let mut out: Vec<u8> = (head.join("\n") + "\n").into_bytes();
        let mut p = aged();
        let mut p = Pack::empty("Core.Path", "std");
        let mut p = Pack::empty("Core.Path", "std");
        let mut p = Pack::empty("M", "");
        let mut p = Pack::empty("M", "std");
        let mut p = Pack::empty("M", "std");
        let mut p = Pack::empty("M", "std");
        let mut p = Pack::empty("M", "std");
        let mut p = Pack::empty("M", "std");
        let mut p = Pack::empty("M", "std");
        let mut p = Pack::empty("M", "std");
        let mut p = Pack::empty("M", "std");
        let mut per_record: Vec<Vec<usize>> = Vec::with_capacity(records.len());
        let mut pos = 0;
        let mut q = Pack::empty("M", "std");
        let mut r = Reader {
        let mut read_ix: TextMap<&Read, usize> = TextMap::default();
        let mut reads: Vec<(u8, usize, &Digest)> = Vec::new();
        let mut records = Vec::with_capacity(n.min(bytes.len() / 40));
        let mut scope = crate::scope::GlobalTable::default();
        let mut table = crate::elab::Table::default();
        let mut undo = crate::artifact::Undo::default();
        let mut undo = crate::artifact::Undo::default();
        let mut without: Vec<u8> = (head.join("\n") + "\n").into_bytes();
        let n = r.uint().map_err(damaged)? as usize;
        let names: Vec<&str> = r.rows.0["globals"]
        let newer = format!("--@ antt-records {}\n--@ shiny new\n", FORMAT + 1);
        let note = note.unwrap();
        let of = [self.module.clone(), self.library.clone()];
        let oldest = generation.saturating_sub(KEEP_GENERATIONS);
        let one = {
        let out = lent.lend(&key(2)).unwrap();
        let pack = Pack::decode_body(bytes, &h)?;
        let path = tmp("damaged");
        let path = tmp("empty");
        let path = tmp("evict");
        let path = tmp("marks");
        let path = tmp("overgrown");
        let path = tmp("roundtrip");
        let per_extra = (three - one) / 2;
        let read = |bytes: &&[u8]| Pack::decode(bytes).expect("a pack").0;
        let read_back = Pack::decode(&bytes).and_then(|(back, _)| {
        let records = &self.records;
        let refused = p.save_by(|_| panic!("nothing is to be written"));
        let rest = &bytes[header_end..];
        let same = Pack::decode(&bytes)?.0.records == left.records;
        let sd = |k: &str| crate::elab::derived::SortDerived {
        let seen = looked_at.get(&key(2)).cloned().unwrap();
        let tables = (|| -> Result<Vec<Read>, String> {
        let tag_at = body_start + 4 + 1 + (1 + 4) + 1;
        let tail = format!("--@ body {}\n", body.len());
        let text = String::from_utf8_lossy(&bytes[..header_end]).into_owned();
        let three = p.encode().len();
        let use_one = |q: &mut Pack, k: u8| {
        let written = match read_back {
        library: &str,
        match crate::artifact::enter_tables(
        match digest {
        match Pack::of_bytes(&bytes, module, library) {
        match self.index.get(&record.key) {
        members: &[crate::ast::GlobalId],
        module: &str,
        module: &str,
        Ok((pack, h.kernel))
        Ok(bytes.len())
        Ok(Pack {
        origin: crate::span::Origin,
        origin: crate::span::Origin,
        origin: crate::span::Origin,
        origin: crate::span::Origin,
        out
        out
        out.extend_from_slice(&body);
        out.extend_from_slice(head.as_bytes());
        out.extend_from_slice(rest);
        out.extend_from_slice(tail.as_bytes());
        out.push_str(&format!(
        p
        p.generation = 3;
        p.generation = KEEP_GENERATIONS + 3;
        p.put(Record {
        p.put(record(1, 0));
        p.put(record(1, 0));
        p.put(record(1, 1));
        p.put(record(1, 2));
        p.put(record(1, 3));
        p.put(record(1, 3));
        p.put(record(2, 0));
        p.put(record(2, 0));
        p.put(record(2, 0));
        p.put(record(2, 0));
        p.put(record(2, 3));
        p.put(record(3, 3));
        p.put(record(7, 2));
        p.records[1].last_hit = late + 2;
        p.save(&path).unwrap();
        p.save(&path).unwrap();
        p.save(&path).unwrap();
        p.save(&path).unwrap();
        p.save(&path).unwrap();
        p.save(&path).unwrap();
        p.save(&path).unwrap();
        p.save_by(|b| {
        Pack {
        pack.records().iter().map(|r| r.key.0[0]).collect()
        Pack::decode_body(bytes, &h)
        Pack::empty(&self.module, &self.library)
        Pack::of_a_read(std::fs::read(path), module, library)
        Pool(earlier.iter().map(read).collect())
        prefix: &str,
        put: impl FnOnce(&[u8]) -> std::io::Result<()>,
        put_uint(&mut body, names.len() as u64);
        put_uint(&mut body, reads.len() as u64);
        put_uint(&mut body, records.len() as u64);
        q.put(record(1, 0));
        q.records.push(record(1, 0));
        q.save(&path).unwrap();
        read: std::io::Result<Vec<u8>>,
        Record {
        record.last_hit = self.generation;
        RecordKey([k; 32])
        refused: bool,
        refused: bool,
        same.then_some(bytes).ok_or("other records".to_string())
        scope_globals: &'t crate::scope::GlobalTable,
        scope_globals: &crate::scope::GlobalTable,
        scope_globals: &crate::scope::GlobalTable,
        scope_globals: &mut crate::scope::GlobalTable,
        self.generation
        self.given
        self.ids()
        self.index = (self.records.iter().enumerate())
        self.index.get(key).map(|&i| &self.records[i])
        self.lent.contains(key)
        self.lent.remove(&record.key);
        self.lent.remove(key);
        self.made.contains(key)
        self.made.insert(record.key);
        self.made.remove(key);
        self.marks_due
        self.marks_due = false;
        self.marks_due |= age > REFRESH_AFTER;
        self.records.is_empty()
        self.records.len()
        self.records.sort_by_key(|r| r.key);
        self.records[i] = record;
        self.records[i].last_hit = self.generation;
        self.rows.iter().copied()
        self.save_by(|bytes| {
        self.used.insert(*key);
        self.used.insert(record.key);
        self.used.remove(key);
        Some(&self.records[i])
        Some(std::mem::replace(&mut self.records[self.index[key]], kept))
        std::env::temp_dir().join(format!(
        std::fs::write(&path, &bytes).unwrap();
        std::fs::write(&path, &bytes[..bytes.len() - 3]).unwrap();
        std::fs::write(&path, &foreign).unwrap();
        std::fs::write(&path, rewritten(&bytes, "library", "other")).unwrap();
        table.fields.insert((RecordId(0), 0), GlobalId(7));
        table: &crate::elab::Table,
        table: &mut crate::elab::Table,
        true
        undo.derived
        undo.derived.push((
        undo.fields.push((
        undo.fields.push((
        undo.rollback(&mut table, &mut scope);
        use antt_terms::syntax::RecordId;
        use crate::ast::GlobalId;
        use crate::ast::GlobalId;
        use crate::scope::{FileId, GlobalEntry, GlobalTable};
        use_one(&mut q, 1);
        use_one(&mut q, 1);
        use_one(&mut q, 2);
        use_one(&mut q, 2);
        use_one(&mut q, 3);
        while bytes[pos..].starts_with(b"--@ ") {
        without.extend_from_slice(rest);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        })()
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
    #[test]
    #[test]
    ) -> (Pack, Option<String>) {
    ) -> Result<(), String> {
    ) -> Result<(), String> {
    ) -> Result<Entered, (String, Vec<crate::elab::Unfilled>)> {
    ) -> Result<Rows, crate::artifact::NotWritten> {
    ) -> std::io::Result<usize> {
    ) -> Vec<(&'t str, crate::ast::GlobalId)> {
    // (a name in a line of a report cannot end the line: antt_text::names)
    // ------------------------------------------------------------------------ encoding
    ///
    ///
    /// ([`crate::artifact::fits_declared`]; `first`: the tables' length). An install asks before
    /// ([`crate::artifact::sites_fit`]). An install asks before anything of the record enters the
    /// ([`crate::artifact::stands_for_a_held_item`]). An install asks before anything of the record
    /// ([`Pack::keep_as`]); the others are not saved.
    /// (scope checker's name, id) for every global entered, in the order they were entered: what an
    /// (tests) The records that this run installed or made, as a pack's bytes, read back before they are returned.
    /// (The header first: another build's or module's pack is refused before its body is read.)
    /// [`Pack::get`], with the record moved out, so that the caller can read it while it borrows the
    /// [`Pack::marks_due`] remembers if it was old.
    /// [`Pack::read`], of what the read of the file gave.
    /// [`Pack::save`] with the file's bytes given to `put`, whose success is the write's.
    /// [`REFRESH_AFTER`] generations old
    /// `prefix`: what the module's kernel names begin with. `Err` names a member that was not
    /// `Table::fields`, `Table::derived`, and the group's
    /// `true`: the pack is to be written. (A record of this pack's own stays under its key, whichever kind of run made it.)
    /// A pack of the same module and library with no records.
    /// A pack with no records.
    /// A pack's bytes with one header line replaced and the digest recomputed, as another
    /// a record was taken to be reused this run ([`Pack::get`]) whose mark was more than
    /// A run for which this holds installed or made a record, so it is one that the older rule had
    /// admitted (unless the group is a `refused` one that has a record), a site before `origin` (a caller's mistake), or a row
    /// all, of one size, that share nothing. (From eleven on a due mark asks for it too.)
    /// already installed under `module`'s prefix, the group now beginning at `origin`: the
    /// and are dropped; while they are there, every run that opens the pack reads, hashes and
    /// and the pack holds more than twice as many of its own (what a pack below has lent does not
    /// anything of the record enters the kernel or a table.
    /// bytes.
    /// count). Such a pack is rewritten though nothing else asks for it. The rewrite advances the
    /// declarations `datas`, and the `exports` it contributed. Owner
    /// decodes them all. (Under the older rule, by which every run that reused a record rewrote
    /// Drop the record under `key`, if any (a record whose install went wrong part-way: a check
    /// each with the name, kind and site of its scope checker's entry
    /// elaborator's and scope checker's globals (the first of them fill `declared`, the cells of the
    /// empty. What it does NOT do, and an install must: bind the entered names in the scoper for
    /// Enter `record` (replacing one with the same key), hit in this generation.
    /// Enter the rows into the tables of a session in which the group's kernel items are
    /// enters the kernel or a table.
    /// entries — what the group itself entered, in the order given), the derived-definition tables of its data
    /// export set. On `Err` the tables are as they were before the call, and the cells come back
    /// generation only if the write succeeded; returns how many bytes it wrote. A write that failed
    /// generation, so the records that nobody uses grow old
    /// group's data declarations (antt-text's decoder returns the signatures), so that the
    /// has still dropped those records from the pack; saved again unchanged, it writes the same
    /// header names ([`Pack::read`] is what also requires this build and a given module, and
    /// How many records of earlier runs the pack was given.
    /// how many records of earlier runs the pack was given: those that it was read with, and those that were lent to it. What the run
    /// If the rest is not dead, but belongs to other sets of records that runs use in turn, nothing
    /// indices are relative to `members`, sites relative to `origin`, where the group begins.
    /// install matches against the scoped group's declared tokens to bind them in the scoper.
    /// is dropped and every run rewrites, as under the older rule: so with three to twenty sets in
    /// Its module and library, and the keys of the records that this run has made.
    /// kernel or a table, so that a record with a misplaced site is declined with nothing half done.
    /// Loaded at a late generation: record 3's mark is too old for the next. This run has made records 1 and 2.
    /// long as the group's own text is unchanged — which a key that covers that text, as the
    /// makes, replaces or drops does not move it
    /// module's own artifact can still be written. The entered SITES are re-based by `origin` and exact as
    /// more than [`REFRESH_AFTER`] generations old.
    /// names the group declared ahead, in that order; the rest are appended — `Entered` says which),
    /// one `holds` accepts: a range of the file's text on character boundaries, or a ticket of its table
    /// or when a reuse of it was last written down. A reuse moves it in memory ([`Pack::get`]);
    /// pack's owner mutably. Until [`Pack::take_back`] the pack holds an empty record under the key:
    /// Panics at bytes that are no pack.
    /// Parse a whole file of this FORMAT, whichever build wrote it: the pack and the build id its
    /// Puts a record that [`Pack::lend`] moved out in its place again.
    /// read and never written. Where both hold a record under one key, this pack's stands. A record that the run installs becomes this pack's
    /// read, encode or save none of the pack's records before then.
    /// refuses another build's pack before reading its body).
    /// reuse rule's does, guarantees.
    /// rewrite the pack, too.
    /// saving at once: each writes a whole file, the later rename wins). The pack takes the new
    /// Take `other`'s records into this pack, for this run alone: `other` is the module's pack in a directory below the cache, which is
    /// that a reader would refuse.
    /// that is written down only if the run rewrites the pack ([`REFRESH_AFTER`]).
    /// that reads what this one saves elaborates the group and records it afresh).
    /// the file's later groups (private ones included), and restore `Table::data_sigs` for the
    /// The first kernel item already in `g` that a row, or a table of derived definitions, is for
    /// the generation the pack was loaded at; [`Pack::save`] writes `generation + 1`
    /// The header of `bytes`, checked against the body's length and the digest.
    /// The ids entered, in the order they were entered.
    /// The keys of the records in `bytes`, in their order.
    /// The pack `bytes` are, if they are undamaged, this build wrote them, and they are of `module` and `library`; else why not.
    /// The pack at `path` for `module`, or an empty one together with WHY when there is no
    /// the pack, they aged of themselves.)
    /// The record under `found` has been installed. If a pack below lent it, it is this pack's from now on, under `own`, the key that this run gives its group; and the answer is
    /// The record under `key` has been installed in place of elaborating its group.
    /// The record under `key` without marking it.
    /// The record under `key`, if any, to be reused: its mark is moved to this generation, and
    /// The record's MARK: the generation the pack was at (as loaded) when the record was written,
    /// The records after a parsed header.
    /// The records of `module`, taken out of the pool. Of two under one key, the earlier in the list stands.
    /// the records that a pack in a directory below the cache has lent ([`Pack::borrow_from`]) and that this run has not used: they are never saved
    /// the records this run installed or made ([`Pack::overgrown`])
    /// the records this run made
    /// The rows a group added: its globals `members` (the elaborator's and the scope checker's
    /// The scope checker's name of every global the rows hold, in their order.
    /// The whole file's bytes at the current generation, under this build's id.
    /// this call's own, renamed into place (`crate::atomic_write::write_atomic`; two processes
    /// too old for it ([`KEEP_GENERATIONS`]), through a temporary file of
    /// usable pack there (no file; damaged; another build's or module's; unreadable).
    /// Whether every declaration site of the rows, with the group now beginning at `origin`, is
    /// Whether most of the pack is dead weight to this run: the run installed or made some records,
    /// Whether the first rows are those of the names the group declared ahead, `ahead`, in that order,
    /// Whether the marks that this run moved are worth a rewrite by themselves: one of them was
    /// Whether the record under `key` is one that a pack below has lent, and that the run has not installed yet.
    /// Whether this run has made the record under `key`.
    /// Write the pack to `path` as generation `generation + 1`, dropping the records whose mark is
    /// writer of this format would have produced them.
    body_start: usize,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    count: usize,
    fn a_damaged_foreign_or_misnamed_pack_is_empty_with_a_reason() {
    fn a_pack_is_overgrown_when_it_holds_more_than_twice_what_the_run_used() {
    fn a_pack_round_trips_and_replaces_by_key() {
    fn a_pack_that_does_not_read_back_is_not_written_and_keeps_its_generation() {
    fn after_a_write_that_failed_the_pack_saved_again_writes_the_same_bytes() {
    fn aged() -> Pack {
    fn an_empty_pack_and_one_of_another_build_or_library() {
    fn an_undo_log_puts_the_three_maps_back() {
    fn bytes_of(p: &mut Pack) -> Vec<u8> {
    fn decode_body(bytes: &[u8], h: &PackHeader) -> Result<Pack, String> {
    fn enter_leaves_the_tables_as_they_were_when_it_refuses() {
    fn key(k: u8) -> RecordKey {
    fn keys_in(bytes: &[u8]) -> Vec<u8> {
    fn lend_then_take_back_leaves_the_pack_as_get_does() {
    fn of_bytes(bytes: &[u8], module: &str, library: &str) -> Result<Pack, String> {
    fn only_an_old_mark_makes_a_reuse_ask_for_a_rewrite() {
    fn parse(bytes: &[u8]) -> Result<PackHeader, String> {
    fn reads_shared_between_records_are_written_once() {
    fn record(k: u8, reads: usize) -> Record {
    fn records_not_hit_for_keep_generations_are_dropped_at_save() {
    fn rewritten(bytes: &[u8], key: &str, line: &str) -> Vec<u8> {
    fn stated<S: AsRef<str>>(names: &[S]) -> Vec<std::borrow::Cow<'_, str>> {
    fn tmp(name: &str) -> std::path::PathBuf {
    fn what_decode_refuses_and_how_it_says_so() {
    for r in pack.records() {
    generation: u32,
    generation: u32,
    given: usize,
    index: Map<RecordKey, usize>,
    kernel: String,
    lent: Set<RecordKey>,
    let h = PackHeader::parse(bytes)?;
    let mut out = String::from_utf8_lossy(&bytes[..h.body_start]).into_owned();
    let pack = Pack::decode_body(bytes, &h)?;
    library: String,
    library: String,
    made: Set<RecordKey>,
    marks_due: bool,
    module: String,
    module: String,
    Ok(out)
    pub exports: crate::scope::ModuleExports,
    pub fn empty(module: &str, library: &str) -> Pack {
    pub fn encode(&self) -> Vec<u8> {
    pub fn enter(
    pub fn fit_declared(
    pub fn generation(&self) -> u32 {
    pub fn get(&mut self, key: &RecordKey) -> Option<&Record> {
    pub fn ids(&self) -> impl Iterator<Item = crate::ast::GlobalId> + '_ {
    pub fn installed(&mut self, key: &RecordKey) {
    pub fn is_empty(&self) -> bool {
    pub fn len(&self) -> usize {
    pub fn marks_due(&self) -> bool {
    pub fn module(&self) -> &str {
    pub fn names(&self) -> Vec<&str> {
    pub fn names<'t>(
    pub fn of_group(
    pub fn overgrown(&self) -> bool {
    pub fn peek(&self, key: &RecordKey) -> Option<&Record> {
    pub fn put(&mut self, mut record: Record) {
    pub fn read(path: &std::path::Path, module: &str, library: &str) -> (Pack, Option<String>) {
    pub fn records(&self) -> &[Record] {
    pub fn remove(&mut self, key: &RecordKey) {
    pub fn save(&mut self, path: &std::path::Path) -> std::io::Result<usize> {
    pub fn save_by(
    pub fn sites_fit(
    pub fn to_hex(&self) -> String {
    pub items: ItemBlob,
    pub key: RecordKey,
    pub last_hit: u32,
    pub reads: Arc<[Read]>,
    pub report: ReportJson,
    pub rows: Rows,
    pub rows: Vec<crate::ast::GlobalId>,
    pub(crate) fn borrow_from(&mut self, other: Pack) {
    pub(crate) fn decode(bytes: &[u8]) -> Result<(Pack, String), String> {
    pub(crate) fn emptied(&self) -> Pack {
    pub(crate) fn given(&self) -> usize {
    pub(crate) fn is_lent(&self, key: &RecordKey) -> bool {
    pub(crate) fn keep_as(&mut self, found: &RecordKey, own: RecordKey) -> bool {
    pub(crate) fn lend(&mut self, key: &RecordKey) -> Option<Record> {
    pub(crate) fn made(&self) -> ([String; 2], Vec<RecordKey>) {
    pub(crate) fn made_now(&self, key: &RecordKey) -> bool {
    pub(crate) fn of(earlier: &[&[u8]]) -> Pool {
    pub(crate) fn of_a_held_item(&self, g: &antt_terms::Globals) -> Option<&str> {
    pub(crate) fn of_a_read(
    pub(crate) fn of_this_run(&self) -> Result<Vec<u8>, String> {
    pub(crate) fn take(&mut self, module: &str) -> Pack {
    pub(crate) fn take_back(&mut self, record: Record) {
    reason = "the cache's own code: the saved form of records, and the entering of a record's rows into the tables"
    records: Vec<Record>,
    use super::*;
    used: Set<RecordKey>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#![allow(
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Debug)]
#[derive(Debug)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!                                         format 9: `crate::checksum`)
//!                                         generation the pack was at when the record was written,
//!                                         or when a reuse of it was last written down
//! "ATR4"; the NAME table — a count, then that many strings (every distinct name a read
//! ([`crate::session::Cache::records_path_of`]); a text header, then a binary body; `antt print` lists one):
//! ([`KEEP_GENERATIONS`]). A reuse renews the mark only if its own run rewrites the pack; it asks
//! (`crate::incr::reuse::decode_reports`, [`Rows::sites_fit`]).
//! (Format 1 wrote each read inline in its record; a module's groups mostly read the same
//! --@ antt-records 10
//! --@ body <n>                            the header's last line: n bytes of body follow
//! --@ digest xxh64:<hex>                  a checksum of all the file's bytes except this line (XXH64 since
//! --@ generation <g>                      counts the pack's rewrites; a record's MARK is the
//! --@ kernel <build id>                   as the artifact's: format, crate version, build stamp
//! --@ library <name>
//! --@ module <library>.<module>
//! --@ records <n>
//! 3 and 4 are reserved), its name's index in the name table, and its hash (32 bytes); the
//! ```
//! ```text
//! `open` line: the fields that the line opens, each with its name, labels and fixity, or `null`). Integers are unsigned
//! about four fifths, the packs by about a third. Format 2 had no read
//! admissions rest on, exactly as an artifact is.
//! again, then n records in the order of their keys, each: key (32 bytes); last hit (uint, the record's mark);
//! and the context its elaboration depends on, together with the list of what its elaboration
//! artifact's interface object; report — length-prefixed UTF-8 JSON (of a function or a record cut off at an
//! believed. Its rows and report have the standing
//! build or module, or unreadable is treated as EMPTY and said so — a cold cache, never an error
//! docs/packaging.md §4.3a for the module's checked artifact). This module is the persisted
//! docs/parallelism.md, "Signed object files" and the paragraph after it).
//! for that itself once the mark is old enough ([`REFRESH_AFTER`]). A run that used some of a
//! form and its vocabulary; what computes keys and reads, and what installs a record, lives with
//! FORMAT (one file per module, `records/<library>.<module>.decls.oantt`
//! holding a record per declaration group — what elaborating that group produced (its kernel
//! holding the group's kernel items; rows — length-prefixed UTF-8 JSON, the group's slice of an
//! installed, by the same grant a loaded module's are: the pack is part of what the kernel's
//! is not built for packs any more than for artifacts (what signing would and would not change:
//! items, its rows in the elaborator's tables, its report), keyed by a hash of the scoped group
//! Its items are admitted on trust when
//! kernel build id must match, as for an artifact. A pack that is damaged (digest), of another
//! kind (0 scope, 1 interface, 2 body, 5 constructor-name sharing, 6 name taken, 7 module named;
//! kinds 5 and 6. Format 3 had no read kind 7. Until format 8 a term shown in a report carried a fourth part, whether a path's
//! LEB128, a string is its byte length then UTF-8.
//! names, and on the proof-heavy library that prompted the tables they cut the reads' bytes by
//! of this pack mentions); the READ table — a count, then per distinct read its
//! pack's records also rewrites it if it holds more than twice as many ([`Pack::overgrown`]).
//! positions in them held against the file's text before an install uses them
//! READ — so that a later check of the same file can install a group whose key matches and
//! reads — a count, then
//! record count n
//! that many indices into the read table; items — one length-prefixed antt_text::binary body
//! that stops a check. A rewrite drops the records whose mark has grown too old
//! the artifact's interface line has, the
//! The digest detects damage, not authorship: signing, which would make a record attributable,
//! the elaborator.
//! The per-declaration RECORD STORE: for each module, one PACK file in the cache directory
//! There is no source hash: records are keyed by content and outlive edits of the file; the
//! TRUST, as for the artifact (`crate::artifact`, TRUST): a record is a cache entry, and is
//! two ends were one term, which only `antt suggest` read. Until format 13 a note in a report was its place and its words, without its kind.
//! Until format 15 a pack held the order in which its module's definitions were admitted.)
//! whose reads still hold instead of elaborating it (docs/parallelism.md "Incrementality";
/// (tests) The packs that an entry is handed as bytes (`Entry::open_recording`): what earlier runs' [`Pack::of_this_run`] gave.
/// `antt print X.decls.oantt`: the header as written, then a line per record and per read — for
/// A group's kernel items in antt-text's binary form (one body: `antt_text::binary`).
/// A group's key: the SHA-256 the elaborator computes over the scoped group and the context
/// A group's rows: its slice of a checked artifact's interface object (the JSON the artifact
/// a pack of this format from any build.
/// A pack's header.
/// A record whose mark ([`Record::last_hit`]) says generation `h` is kept by every rewrite up to
/// A reuse does not by its mark have the pack rewritten while the mark is at most this many
/// a rewrite, so a run that rewrites nothing ages no record. A reuse that is not written down is
/// asks for succeeds.
/// export set the group declared.
/// forgotten; even so, a record reused while its pack was at generation `g` is kept by every
/// generation `h + KEEP_GENERATIONS` and dropped by the next.
/// generations behind the generation the pack was loaded at ([`Pack::marks_due`]). A generation is
/// its elaboration depends on.
/// One group's record.
/// One module's records.
/// rewrite up to `g + KEEP_GENERATIONS - REFRESH_AFTER` at least, if the rewrite that a due mark
/// The body's first four bytes.
/// The format's version; part of the header's first line and checked on load.
/// What [`Rows::enter`] entered: the rows of both tables, in the order it entered them, and the
/// writer produces and its reader enters into the tables).
impl Entered {
impl Pack {
impl PackHeader {
impl Pool {
impl RecordKey {
impl Rows {
mod tests {
pub const FORMAT: u32 = 28;
pub const KEEP_GENERATIONS: u32 = 20;
pub const MAGIC: &[u8; 4] = b"ATR4";
pub const REFRESH_AFTER: u32 = KEEP_GENERATIONS / 2;
pub fn print(bytes: &[u8]) -> Result<String, String> {
pub struct Entered {
pub struct ItemBlob(pub Vec<u8>);
pub struct Pack {
pub struct Record {
pub struct RecordKey(pub [u8; 32]);
pub struct Rows(pub serde_json::Value);
pub use antt_bytes::reads::{NAME_FREE, NAME_NOT_CARRIED, NAME_TAKEN, Read, ReadKind};
pub use antt_formats::head::ReportJson;
pub(crate) struct Pool(Vec<Pack>);
pub(crate) use antt_bytes::bytes::{Reader, put_bytes, put_str, put_uint};
struct PackHeader {
use antt_text::hash::Digest;
use crate::hash::{Map, Set, TextMap};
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
