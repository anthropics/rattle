






















































                                    binder,
                                    describe,
                                    from: None,
                                    head,
                                    kind: crate::report::OriginKind::from_name(&kind)?,
                                    site: abs(&site)?,
                                Some(crate::report::Origin {
                                })
                            .as_array()?
                            .collect::<Option<_>>()?,
                            .collect::<Option<_>>()?,
                            .filter(|_| rooted)
                            .get("own")?
                            .iter()
                            .map(own)
                            .strip_prefix("package.")
                            .unwrap_or(path);
                            arena,
                            at,
                            at,
                            doing,
                            gave_the_term: r.get(3)?.as_bool()?,
                            instance: true,
                            let (length, label) = path.split_at_checked(1)?;
                            m.get(1)?.as_str()?,
                            name: "o".into(),
                            None => None,
                            serde_json::from_value(r.clone()).ok()?;
                            Some((kind, head, binder, site, describe)) => {
                            Some(way.clone())
                            steps,
                            steps,
                            tactic,
                            term,
                            way.push(label.to_string());
                            way.truncate(length.parse::<usize>().ok()?.checked_sub(1)?);
                            whose,
                            }
                        (antt_text::atoms::canonical(path), Some(levels.trim()))
                        ),
                        *to = from.as_u64()?;
                        .collect(),
                        .map(|(what, at, steps)| json!([what, rel(*at), steps])).collect::<Vec<_>>(),
                        .map(|it| json!([it.tactic, rel(it.at), it.steps, it.gave_the_term])).collect::<Vec<_>>(),
                        .scan(Vec::new(), |way: &mut Vec<String>, path| {
                        binder: Some("x".into()),
                        body: s(3)?,
                        crate::ast::ImplicitBinder {
                        crate::ast::ImplicitBinder::in_braces("X"),
                        crate::elab::error::ElabError::of_a_name_that_was_not_admitted(
                        d.memory.elaboration_peak_bytes, d.memory.kernel_peak_bytes,
                        d.memory.elaboration_peak_charged_bytes, d.memory.kernel_peak_charged_bytes,
                        describe: "it".into(),
                        elaboration: largest.first()?.as_u64()?,
                        elaboration: read(toil.first()?)?,
                        EntryKind::Cof,
                        EntryKind::Def,
                        EntryKind::Dim,
                        EntryKind::Prf,
                        EntryKind::Term,
                        from: None,
                        head: Some("f".into()),
                        implicit: (f.get(2)?.as_array()?.iter().map(binder_from_json))
                        kernel: largest.get(1)?.as_u64()?,
                        kernel: read(toil.get(1)?)?,
                        kind: crate::report::OriginKind::Implicit,
                        labels: lines(f.get(0)?)?,
                        let (doing, whose, steps, term): (_, Option<(String, _, _, _, _)>, _, _) =
                        let (tactic, at, steps) = row(r)?;
                        let path = path
                        let r = r.as_array()?;
                        let what = r.first()?.as_str()?.to_string();
                        let whose = match whose {
                        name: a.first()?.as_str()?.into(),
                        of,
                        own_work: d
                        return None;
                        return None;
                        row.doing,
                        row.steps,
                        row.term,
                        row.whose.as_ref().map(|o| json!([o.kind.name(), o.head, o.binder, rel(o.site), o.describe])),
                        serde_json::Value::Null => Some(None),
                        site,
                        solved_late: rows("late")?.map(row).collect::<Option<_>>()?,
                        Some((what, abs(r.get(1)?)?, r.get(2)?.as_u64()?))
                        Some(crate::elab::DearCall {
                        Some(crate::report::OwnRow {
                        tactic_calls: rows("calls")?.map(call).collect::<Option<_>>()?,
                        ty: decode_shown(f.get(1)?)?,
                        ty: s(2)?,
                        unfolded,
                        v => v.as_u64().map(Some),
                        what: s(1)?,
                        })
                        })
                        })
                        },
                        };
                    "aux": d.auxiliary.iter().map(|a| json!([&*a.name, a.what, a.ty, a.body])).collect::<Vec<_>>(),
                    "axiom": d.status == Status::Axiom,
                    "calls": d.spent.iter().flat_map(|s| &s.tactic_calls)
                    "goals": d.goals.iter().map(|g| encode_goal(g, &rel)).collect::<Vec<_>>(),
                    "holed": d.stands_in_with_holes(),
                    "kind": d.kind.name(),
                    "largest": [d.steps.largest_task.elaboration, d.steps.largest_task.kernel],
                    "late": d.spent.iter().flat_map(|s| &s.solved_late)
                    "memory": [
                    "metas": [d.counters.metas_created, d.counters.metas_solved],
                    "name": d.name,
                    "notes": d.noted.iter().map(|n| json!([rel(n.at), n.kind.key(), n.words()])).collect::<Vec<_>>(),
                    "own": d.spent.iter().flat_map(|s| &s.own_work).map(|row| json!([
                    "phases": d.steps.phases.0,
                    "span": rel(d.span),
                    "spent": d.spent.as_ref().map(|s| json!([s.of, s.unfolded])),
                    "steps": [d.steps.elaboration, d.steps.kernel, d.steps.generated],
                    "toil": [d.steps.toil.elaboration, d.steps.toil.kernel],
                    &path, levels, rooted, names,
                    )
                    .collect::<Option<Vec<_>>>()
                    .collect::<Option<Vec<_>>>()?,
                    .find(|k| k.name() == kind)?,
                    .into(),
                    .into_iter()
                    .map(|line| Some(line.as_str()?.to_string()))
                    .map(|name| Some(name.as_str()?.to_string()))
                    .map(|path| path.split(' ').map(String::from).collect())
                    // (it stands in by its signature: [`stands_by_its_signature`]; or it is an axiom: [`is_an_axiom`]; else it is admitted)
                    // (null: no task reported toil; any other non-number makes the record unreadable)
                    ]
                    ])).collect::<Vec<_>>(),
                    ],
                    ],
                    at: abs(h.get(2)?)?,
                    crate::session::LargestTask {
                    crate::session::Toil {
                    doing: "cutting".into(),
                    face: f.first()?.as_str()?.to_string(),
                    fields: (r.get(3)?.as_array()?.iter().map(field)).collect::<Option<_>>()?,
                    for (to, from) in phases.0.iter_mut().zip(kept) {
                    if kept.len() != phases.0.len() {
                    implicit: vec![
                    in_scope: e.get(4)?.as_bool()?,
                    is_the_call: f.get(2)?.as_bool()?,
                    kind: [
                    labels: lines(p.get(1)?)?,
                    labels: vec!["f".into(), "g".into()],
                    left_out: u32::try_from(r.get(4)?.as_u64()?).ok()?,
                    lent: lines(r.get(5)?.get(2)?)?,
                    let (of, unfolded) = serde_json::from_value(kept.clone()).ok()?;
                    let [at, kind, words] = n.as_array()?.as_slice() else {
                    let a = a.as_array()?;
                    let call = |r: &Value| {
                    let kept = d.get("phases")?.as_array()?;
                    let kind = crate::report::NoteKind::of_key(kind.as_str()?)?;
                    let largest = d.get("largest")?.as_array()?;
                    let mut phases = crate::elab::PhaseSteps::default();
                    let own = |r: &Value| {
                    let read = |v: &serde_json::Value| match v {
                    let row = |r: &Value| {
                    let rows = |key| Some(d.get(key)?.as_array()?.iter());
                    let s = |i: usize| Some(AuxReport::words(a.get(i)?.as_str()?));
                    let toil = d.get("toil")?.as_array()?;
                    lines: opt(f.get(3)?, lines)?,
                    module: r.get(1)?.as_str()?.into(),
                    name: e.first()?.as_str()?.to_string(),
                    name: opt_str(h.get(1)?)?,
                    None => (path.into(), None),
                    note: opt_str(e.get(5)?)?,
                    number: u32::try_from(h.first()?.as_u64()?).ok()?,
                    paths: (lines(r.get(5)?.get(0)?)?.iter())
                    paths_are_whole: r.get(5)?.get(1)?.as_bool()?,
                    phases
                    record: r.get(2)?.as_str()?.into(),
                    row["refused"] = true.into();
                    site: abs(w.first()?)?,
                    Some(
                    Some((path, levels)) => {
                    Some(AuxReport {
                    Some(Box::new(crate::elab::Spent {
                    Some(crate::report::FieldLine {
                    Some(Note::new(abs(at)?, kind, words.as_str()?))
                    steps: 11_000,
                    term: at.map(|_| (5, None)),
                    term: opt(f.get(1)?, decode_shown)?,
                    text: w.get(1)?.as_str()?.to_string(),
                    ty: crate::report::Shown::text("A"),
                    ty: opt(e.get(2)?, decode_shown)?,
                    ty_lines: opt(e.get(6)?, lines)?,
                    value: opt(e.get(3)?, decode_shown)?,
                    value_is_spare: e.get(8)?.as_bool()?,
                    value_lines: opt(e.get(7)?, lines)?,
                    variable: p.get(0)?.as_str()?.to_string(),
                    variable: r.get(0)?.as_str()?.into(),
                    whose: at.map(|site| crate::report::Origin {
                    || (before.promised.iter()).any(|(_, items)| items.contains(&d))
                    }
                    }
                    }
                    }
                    }
                    })
                    })
                    }))
                    }),
                    };
                    };
                    };
                    };
                    };
                "`{}` is listed as skipped, and its report is not that of a declaration that was plainly skipped",
                "declaration {} has a position outside its group's own text and tickets: a bug in antt, please report it (the declaration is elaborated again on every run until then)",
                "declaration {} is neither admitted, nor an axiom, nor standing in by its signature with plain holes (it has an error, an obligation, an unadmitted dependency or a probe, or was not admitted by its signature): a record keeps no such report",
                "its report has a position, {v} counted from where the group begins, that is no range of this file's text (past its end, or inside a character) and no ticket of its table"
                "the row `{}` stands for an item admitted before its group",
                "{} has its declaration site outside its group's own text: a bug in antt, please report it (the declaration is elaborated again on every run until then)",
                "{} is declared in a `mod _` block that is not in this file: a bug in antt, please report it (the declaration is elaborated again on every run until then)",
                #[cfg(test)]
                (false, false) => Status::Admitted,
                (false, false) if refused => Status::Rejected,
                (false, true) => Status::Axiom,
                (list.as_array()?.iter())
                (true, _) => Status::HasHoles,
                ))
                ..DeclReport::new(r.name, r.kind, r.span, Status::Admitted)
                .as_array()?
                .collect::<Option<Vec<_>>>()?,
                .collect::<Option<Vec<_>>>()?,
                .contains("[0,1] counted from")
                .contains("[0,4294967296] counted from")
                .filter_map(|row| Some(row.whose.as_ref()?.site)),
                .flat_map(|g| g.waiting.iter().map(|w| w.site)),
                .get("aux")?
                .iter()
                .iter()
                .map(|a| {
                .map(|n| {
                .unwrap_err()
                .unwrap_err()
                all.push(Saved(self.path.clone(), of, made));
                at.json(),
                at: Span { start: 9, end: 10 },
                bytes = Some(b.to_vec());
                came(ItemRef::Def(d))
                crate::report::OwnRow {
                d.depends_on_axioms
                d.depends_on_holes,
                d.kind.name(),
                d.name
                d.name
                d.name
                d.name,
                dirty: false,
                e.span, name, e.arena,
                elab_micros: 0,
                elaboration: steps.first()?.as_u64()?,
                elaboration_peak_bytes: memory.first()?.as_u64()?,
                elaboration_peak_charged_bytes: memory.get(2)?.as_u64()?,
                end: v.get(1)?.as_u64()? as _,
                face: "i = 0".into(),
                fields: vec![crate::report::FieldLine {
                fits(at).then(|| {
                found_without_the_flag: None,
                gave_the_term: true,
                generated: steps.get(2)?.as_u64()?,
                gl.name
                gl.name
                gl.name
                if d.stands_in_refused() {
                in_marks: names(laid.get(3)?)?,
                in_scope: true,
                is_the_call: false,
                json!([f.labels, encode_shown(&f.ty), implicit])
                kernel: steps.get(1)?.as_u64()?,
                kernel_micros: 0,
                kernel_peak_bytes: memory.get(1)?.as_u64()?,
                kernel_peak_charged_bytes: memory.get(3)?.as_u64()?,
                key_without_the_flag: None,
                kind: crate::report::DeclKind::from_name(row.get(1)?.as_str()?)?,
                kind: crate::report::EntryKind::Term,
                largest_task: {
                left_out: 1,
                lent: vec!["c.old".into()],
                lent_by: None,
                let (of, made) = self.pack.made();
                let (path, levels) = match applied.and_then(|it| it.split_once(" {")) {
                let (path, rooted) = (u.get(0)?.as_str()?, u.get(1)?.as_bool()?);
                let applied = (path.strip_prefix('(')).and_then(|it| it.strip_suffix("})"));
                let arena = u32::try_from(m.get(2)?.as_u64()?).ok()?;
                let at = crate::span::Relative::of_json(m.get(0)?)?.at(Default::default())?;
                let e = e.as_array()?;
                let f = f.as_array()?;
                let field = |f: &Value| {
                let h = h.as_array()?;
                let implicit: Vec<Value> = f.implicit.iter().map(binder_json).collect();
                let kind = e.get(1)?.as_str()?;
                let mut all = all.lock().expect("nothing unwinds under it");
                let mut row = json!({
                let names = lines(u.get(2)?)?;
                let w = w.as_array()?;
                lines: (laid.first()?.as_array()?.iter())
                lines: Some(vec!["f".into(), "  g".into()]),
                metas_created: metas.first()?.as_u64()? as u32,
                metas_solved: metas.get(1)?.as_u64()? as u32,
                module: "lib.M".into(),
                name: "h".into(),
                name: row.get(0)?.as_str()?.to_string(),
                None | Some(Value::Null) => None,
                NoRecord::Unrecordable(s)
                note: None,
                noted.set(true);
                Ok(())
                on_axioms: names(row.get(4)?)?,
                on_holes: names(row.get(3)?)?,
                out_of_scope: names(laid.get(2)?)?,
                pack,
                path,
                paths: ["f", "f 0g", "f 0g é", "f h", "k"]
                paths_are_whole: true,
                phases: {
                place
                prefix_without_the_flag: None,
                record: "P".into(),
                reused: true,
                row
                saved: None,
                signature: crate::report::Signature::Admitted,
                Signature::Admitted,
                Signature::HasHoles,
                Signature::Rejected,
                Some(crate::message::Import::supposed(
                Some(crate::report::Projection {
                Some(crate::report::RecordInScope {
                Some(crate::report::ShownHole {
                Some(crate::report::Waiting {
                Some(Entry {
                Some(Face {
                Some(kept) => {
                span: Some(span).filter(|at| at.is_a_place_of(src, tickets))?,
                spoiled: false,
                start: v.get(0)?.as_u64()? as _,
                stats,
                steps: 7_000,
                tactic: "simp".into(),
                term: Some(crate::report::Shown::text("f g")),
                toil: {
                ty: Some(crate::report::Shown::text("B c")),
                ty_lines: Some(vec!["B".into(), "  c".into()]),
                value: Some(crate::report::Shown::text("v w")),
                value_is_spare: true,
                value_lines: Some(vec!["v".into(), "  w".into()]),
                variable: "c".into(),
                whole: laid.get(1)?.as_bool()?,
                }
                }
                }
                })
                })
                })
                })
                })
                })
                })
                })
                });
                })?
                },
                },
                },
                };
                };
                }],
            !simply_admitted || !d.depends_on_holes.is_empty()
            "f".into(),
            "f".into(),
            "f".into(),
            "its refusal names a place outside the group, or holds what no record carries",
            "its report is not in this build's form"
            "memory": [0, 0, 0, 0], "metas": [0, 0], "notes": [], "aux": [], "holed": false, "axiom": false, "goals": []
            "name": "f", "kind": "definition", "span": [0, 4294967296u64], "steps": [0, 0, 0], "largest": [0, 0], "phases": [0, 0, 0, 0, 0, 0],
            "the refusal names places in the text, and the group has moved".into(),
            "{inside}"
            && !d.assumed
            && d.depends_on_unadmitted.is_empty();
            && d.errors.is_empty()
            && d.goals.is_empty()
            && d.obligations.is_empty()
            && d.signature == crate::report::Signature::Admitted
            (_, Some(Relative::Ticket(k))) => Span::ticket(k as usize)?,
            (d.spent.iter().flat_map(|s| &s.own_work))
            (Placed::Nowhere, _) => place,
            )
            )
            )
            )
            )
            )));
            ));
            ));
            *e == crate::elab::error::ElabError::of_a_name_that_was_not_admitted(
            *misplaced.borrow_mut() = Some(format!(
            ..amiss.remove(at)
            ..Default::default()
            ..PackStats::default()
            .any(|(b, _, _)| b.file != gl.site.file)
            .blocks
            .collect()
            .collect(),
            .collect::<Option<_>>()?,
            .collect::<Option<Vec<_>>>()
            .collect::<Option<Vec<_>>>()
            .collect::<Option<Vec<_>>>()?,
            .collect::<Option<Vec<_>>>()?,
            .collect::<Option<Vec<_>>>()?,
            .collect::<Option<Vec<_>>>()?,
            .collect::<Option<Vec<_>>>()?;
            .find(|s| Some(s.name()) == row.get("signature").and_then(Value::as_str))?;
            .into());
            .into());
            .into());
            .into());
            .into_iter()
            .iter()
            .iter()
            .map(|d| {
            .map(|e| {
            .map(|f| {
            .map(|g| decode_goal(g, abs))
            .map(|h| {
            .map(|laid| json!([laid.lines, laid.whole, laid.out_of_scope, laid.in_marks])),
            .map(|line| Some(line.as_str()?.to_string()))
            .map(|n| Some(n.as_str()?.to_string()))
            .map(|r| {
            .map(|u| {
            .map(|w| {
            .module
            .or_default()
            .push_back(at);
            .to_string()
            // (Each path is kept as its length, one digit, and its last label: the labels before that are the first ones of the path before it.)
            // (no record holds it: it is worked out where a definition is elaborated)
            // (of refusals alone)
            // (rows that an install would refuse: as loud as items that do not read back)
            // (said of a whole module, by the session: the rows' writer never returns it)
            // (spelled below)
            // (whoever installs the record says where it came from: session/recorded.rs `admit_recorded`)
            ]
            ])
            _ => None,
            _ => Span { start, end },
            _ => {
            _ if !extent.holds(place) => return None,
            all.as_array()?.iter().map(one).collect()
            assumed: holed || axiom || refused,
            assumed: true,
            auxiliary: d
            back[0].notes,
            block_use: None,
            boundary: vec![crate::report::Face {
            by_shape: None,
            cofibration: None,
            computed: Some("C".into()),
            context: vec![crate::report::Entry {
            counted: false,
            counters: DeclCounters {
            crate::report::DeclKind::Definition,
            crate::report::DeclKind::Definition,
            crate::report::DeclKind::Definition,
            crate::span::Placed::Ticket(k) => crate::span::Relative::Ticket(k).at(origin)?,
            d.goals
            decides: Vec::new(),
            decode(&huge, 0, src)
            decode(&odd, 0, src).unwrap_err(),
            decode(&recorded, 40, src)
            decode_reports(r, at_byte(origin), Toks::new(src, &toks))
            depends_on_axioms: Vec::new(),
            depends_on_holes: Vec::new(),
            depends_on_refused: Vec::new(),
            depends_on_unadmitted: Vec::new(),
            e.in_scope,
            e.kind.name(),
            e.name,
            e.note,
            e.ty_lines,
            e.value_is_spare,
            e.value_lines,
            elaboration: Some(7),
            errors: Vec::new(),
            f.face, f.term.as_ref().map(encode_shown), f.is_the_call, f.lines,
            false => Ok(()),
            goal: Some(crate::report::Shown::text("A b")),
            goals,
            id: "f/?0".into(),
            if let Some(all) = self.saved.as_ref().filter(|_| self.stats.made > 0) {
            inside.contains("[4,7] counted from where the group begins"),
            ItemRef::Data(x) => Some(*x),
            json!([
            json!([at, e.name.as_deref(), e.arena])
            json!([r.variable, r.module, r.record, fields, r.left_out, paths])
            kernel: None,
            KernelRef::Con(c) => came(ItemRef::Data(c.data)),
            KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
            KernelRef::Record(r) => came(ItemRef::Record(r)),
            KernelRef::Set | KernelRef::Tactic(_) | KernelRef::Unadmitted => true,
            KernelRef::Sort(s) => came(ItemRef::Data(s.data)),
            KernelRef::Waiting(_) => unreachable!("a group's own rows do not wait"),
            kind: crate::report::DeclKind::from_name(d.get("kind")?.as_str()?)?,
            left_blank: false,
            let at = d.span.relative_to(Default::default()).unwrap_or(nowhere);
            let at = e.span.relative_to(origin).unwrap_or(nowhere).json();
            let field = |f: &crate::report::FieldLine| {
            let fields: Vec<Value> = r.fields.iter().map(field).collect();
            let kind = std::io::ErrorKind::InvalidData;
            let laid = laid.as_array()?;
            let mentions = (row.get("mentions")?.as_array()?.iter()).map(|m| {
            let names = |list: &Value| {
            let one = |p: &Value| {
            let path = |p: &Vec<String>| format!("{}{}", p.len(), p.last().expect("a label"));
            let paths = (paths, r.paths_are_whole, &r.lent);
            let paths: Vec<String> = r.paths.iter().map(path).collect();
            let raw = crate::token::lex(src).expect("lexes");
            let signature = [
            let simply_admitted = d.status == Status::Admitted && !d.assumed;
            let span = crate::span::Relative::of_json(row.get(2)?)?.at(Default::default())?;
            let started = std::time::Instant::now();
            let toks = crate::layout::layout(src, raw).expect("lays out");
            memory: crate::session::DeclMemory {
            met_before_a_stop: false,
            name: d.get("name")?.as_str()?.to_string(),
            name: None,
            None => table.entered_since(self.rows),
            normal_note: None,
            noted: (d.get("notes")?.as_array()?.iter())
            notes: Vec::new(),
            nth.push(n);
            obligations: Vec::new(),
            of: 20_000,
            open_micros: started.elapsed().as_micros() as u64,
            opened: Vec::new(),
            opened_left_out: 2,
            own_work: Vec::from_iter([None, Some(Span { start: 7, end: 8 })].map(|at| {
            PackFile {
            parts: Default::default(),
            probe: None,
            projections: None,
            record: crate::session::RecordUse::NotAsked,
            records: vec![crate::report::RecordInScope {
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!("declaration {} has a position before its group", d.name).into());
            return Err(format!("{} has a site in another file", gl.name).into());
            return Err(NoRecord::NotReadBack(format!(
            return Err(std::io::Error::new(kind, "a test's fault"));
            return false;
            return None;
            reused: true,
            rows.len() - 1
            rows.push(DeclReport {
            self.pack.save_by(|b| {
            self.stats.bytes = self.pack.save(&self.path)?;
            self.stats.records = self.pack.len();
            self.stats.save_micros = started.elapsed().as_micros() as u64;
            self.stats.written = true;
            shows: Vec::new(),
            signature: crate::report::Signature::Admitted,
            solved_late: vec![("a `_`".into(), Span { start: 9, end: 10 }, 12_000)],
            Some((row, _)) => std::slice::from_ref(row),
            Some((signature, mentions.collect::<Option<Vec<_>>>()?))
            Some(crate::report::ByShape {
            Some(Resting {
            Some(Span {
            Span { start: 0, end: 1 },
            Span { start: 5, end: 6 },
            Span { start: 5, end: 6 },
            span: abs(d.get("span")?)?,
            span: bare.span,
            span: Span { start: 4, end: 5 },
            spent: match d.get("spent") {
            stated_from: Vec::new(),
            stated_lines: Some(vec!["A".into(), "  b".into()]),
            status: match (holed, axiom) {
            Status::Admitted,
            Status::Admitted,
            Status::Admitted,
            steps: DeclSteps {
            tactic_calls: vec![crate::elab::DearCall {
            true => std::fs::remove_file(path),
            ty.map(encode_shown),
            unfolded_lines: Some(vec!["D".into(), "  e".into()]),
            unfolding: vec!["h".into()],
            unfolding_help: None,
            unreachable: None,
            uses: Vec::new(),
            value.map(encode_shown),
            vec![(Span { start: 7, end: 10 }, "a note".to_string()); NoteKind::ALL.len()]
            W::FeltTheLimit(_) => NoRecord::Unrecordable("it felt a limit".to_string()),
            W::ImportFromSource(s) | W::Unadmitted(s) | W::RoundTrip(s) | W::ARunStopped(s) => {
            W::NotReadBack(s) => NoRecord::NotReadBack(s),
            waiting: Vec::new(),
            why,
            || gl.module.blocks.iter().any(|(b, _, _)| b.file != file)
            }
            }
            }
            }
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
            })),
            });
            });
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
            }],
            }],
            }],
            }],
        "at": written.get().then_some(at),
        "boundary": g.boundary.iter().map(|f| json!([
        "by_shape": (g.by_shape.as_ref())
        "cofibration": g.cofibration,
        "computed": g.computed,
        "context": g.context.iter().map(entry).collect::<Vec<_>>(),
        "goal": g.goal.as_ref().map(encode_shown),
        "id": g.id,
        "its reports are in another build's form: read this file with the antt that wrote it"
        "its reports are not in this build's form, or hold a position that is none of the module's source".to_string()
        "name": g.name,
        "normal_note": g.normal_note,
        "refused": bytes.into_iter().map(char::from).collect::<String>(),
        "room": crate::session::room_for_terms(),
        "shows": g.shows.iter().map(|h| json!([h.number, h.name, rel(h.at)])).collect::<Vec<_>>(),
        "span": rel(g.span),
        "stated_lines": g.stated_lines,
        "unfolded_lines": g.unfolded_lines,
        "unreachable": g.unreachable,
        "waiting": g.waiting.iter().map(|w| json!([rel(w.site), w.text])).collect::<Vec<_>>(),
        #[cfg(test)]
        && !d.assumed
        && !d.errors.is_empty()
        && !d.errors.is_empty()
        && (d.errors.iter()).all(crate::elab::error::ElabError::a_tactic_found_no_proof)
        && (d.goals.iter()).all(|g| g.probe.is_none() && g.decides.is_empty())
        && d.assumed
        && d.assumed
        && d.auxiliary.is_empty()
        && d.depends_on_unadmitted.is_empty()
        && d.depends_on_unadmitted.is_empty()
        && d.depends_on_unadmitted.is_empty()
        && d.errors.is_empty()
        && d.errors.is_empty()
        && d.errors.iter().all(plain)
        && d.goals.is_empty()
        && d.goals.is_empty()
        && d.goals.is_empty()
        && d.noted.is_empty()
        && d.obligations.is_empty()
        && d.obligations.is_empty()
        && d.obligations.is_empty()
        && d.obligations.is_empty()
        && d.signature == crate::report::Signature::Admitted
        && d.signature == crate::report::Signature::Admitted
        && d.signature == crate::report::Signature::Admitted
        && d.unfolding_help.is_none()
        && d.unfolding_help.is_none()
        (
        (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
        (d.reused, d.record) = (true, crate::session::RecordUse::NotAsked);
        (d.signature, d.errors, d.status) = (signature, errors, Status::Rejected);
        (e.name.as_deref()).is_some_and(|name| {
        (goal.opened_left_out, goal.records[0].left_out) = (0, 0);
        (list.as_array()?.iter())
        (list.as_array()?.iter())
        (list.as_array()?.iter())
        (reports.iter().all(is_refused_by_tactics)).then_some(reports)
        (rows[at].depends_on_holes, rows[at].depends_on_axioms) = (r.on_holes, r.on_axioms);
        )
        )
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
        )?),
        *bare = DeclReport {
        *d = std::mem::replace(d, blank).settled();
        ..DeclReport::new(d.name.clone(), d.kind, d.span, Status::Rejected)
        .chain(
        .chain(
        .chain((d.spent.iter()).flat_map(|s| s.solved_late.iter().map(|c| c.1)))
        .chain((d.spent.iter()).flat_map(|s| s.tactic_calls.iter().map(|c| c.at)))
        .chain(d.goals.iter().map(|g| g.span))
        .chain(d.noted.iter().map(|n| n.at))
        .collect()
        .collect();
        .collect();
        .filter(|d| {
        .filter_map(|it| match it {
        .map(|d| {
        .map(|row| {
        .map_err(|e| format!("its items do not encode ({e:?})"))?;
        .map_err(|e| NoRecord::NotReadBack(e.to_string()))?;
        // (0..1 and 4..7, all on character boundaries)
        // ([`stands_by_its_signature`])
        // (a note of each kind there is, all at `∀`; the words say nothing of the kind)
        // (a row's place is one of the report's)
        // (a session keeps millions of these lists, most with one entry)
        // (also of a variable whose fields are not listed)
        // (an admitted declaration has no goal, nor has an axiom, which has no hole either)
        // (an install declines a record that has a row for an item its own group did not add)
        // (its site is re-based at install like a report's positions: it must lie in the group's
        // (such a goal comes with a refusal or with a probe, and a record keeps neither)
        // (the group `f : ∀ x` begins at byte 5 of this text, and `∀` stands at bytes 9..12)
        // `decode_reports` over the text `src`
        // a number past 32 bits likewise (cut to 32 bits it would be 0)
        // a sum past 32 bits is refused by itself: recorded three bytes further from the group's
        // and an encoding of another shape says that instead
        // one byte on, the note would begin inside `∀`; then past the end of the text
        // own text, which the key covers)
        // start and moved to the last bytes of 32 bits, every position would wrap into the text
        // the comment above the group two bytes shorter: every position two less
        ])
        ])).collect::<Vec<_>>(),
        _ => None,
        assert!(
        assert!(
        assert!(
        assert!(decode(&far, 2, src).is_ok());
        assert!(decode_reports(&recorded, at_byte(0), Toks::new(src, &toks)).is_err());
        assert!(wrapped.contains("[3,4] counted from"), "{wrapped}");
        assert_eq!(
        assert_eq!(
        assert_eq!(&moved[7..10], "∀");
        assert_eq!((&src[5..6], &src[9..12]), ("f", "∀"));
        assert_eq!((same[0].span, &same[0].noted), (d.span, &d.noted));
        assert_eq!(back.boundary, goal.boundary);
        assert_eq!(back.context, goal.context);
        assert_eq!(back.records, goal.records);
        assert_eq!(back.records, goal.records);
        assert_eq!(back.stated_lines, goal.stated_lines);
        assert_eq!(back.unfolded_lines, goal.unfolded_lines);
        assert_eq!(back[0].noted, of_each_kind(Span { start: 7, end: 10 }));
        assert_eq!(back[0].span, Span { start: 3, end: 4 });
        assert_eq!(back[0].spent, d.spent);
        assert_eq!(back[0].steps, d.steps);
        assert_eq!(same[0].notes, d.notes);
        assert_eq!(super::positions(&d).filter(|at| *at == at_nine).count(), 2);
        assumed: true,
        boundary: (v.get("boundary")?.as_array()?.iter())
        by_shape: opt(v.get("by_shape")?, |laid| {
        cofibration: opt_str(v.get("cofibration")?)?,
        computed: opt_str(v.get("computed")?)?,
        context: entries(v.get("context")?)?,
        counted: v.get("counted").is_some(),
        crate::hash::fit(&mut report.auxiliary);
        crate::hash::fit(&mut report.noted);
        cut: a.get(2)?.as_bool()?,
        d.note_each(of_each_kind(Span { start: 9, end: 12 }));
        d.spent = Some(Box::new(crate::elab::Spent {
        d.steps.toil = crate::session::Toil {
        decides: Vec::new(),
        decls
        Default::default();
        extent.clone(),
        false => Value::Array(rows).to_string(),
        fn decode(r: &ReportJson, origin: u32, src: &str) -> Result<Vec<DeclReport>, String> {
        g, table, scope, members, &datas, origin, own_prefix, refused,
        glued: a.first()?.as_str()?.to_string(),
        goal.records[0].fields.clear();
        goal: opt(v.get("goal")?, decode_shown)?,
        had.entry((d.name.clone(), d.span))
        id: v.get("id")?.as_str()?.to_string(),
        if !admitted && !stands_by_its_signature(d) && !is_an_axiom(d) && report.is_none() {
        if !brought {
        if !extent.holds(gl.site.span) {
        if !is_plainly_skipped(d) {
        if (!holed && !goals.is_empty()) || (holed && axiom) || (refused && (holed || axiom)) {
        if gl
        if gl.site.file != file {
        if self.spoiled {
        if self.to_be_written() {
        if self.to_be_written() {
        if span.is_none() {
        if spans().any(|s| !extent.holds(s)) {
        if spans().any(|s| s.relative_to(origin).is_none()) {
        items: ItemBlob(blob),
        json!([
        key: RecordKey(key.0),
        last_hit: 0,
        left_blank: v["left_blank"] == true,
        let (pack, why) = crate::records::Pack::read(&path, module, library);
        let (signature, errors) = read().ok_or("a skipped declaration's report is not in this build's form, or holds a position that is none of the module's source")?;
        let (ty, value) = (e.ty.as_ref(), e.value.as_ref());
        let abs = |v: &serde_json::Value| {
        let admitted = d.status == Status::Admitted
        let at = met.unwrap_or_else(|| {
        let at_nine = Span { start: 9, end: 10 };
        let axiom = d.get("axiom")?.as_bool()?;
        let back = decode(&recorded, 3, moved).expect("fits");
        let back = decode_reports(&recorded, at_byte(0), Toks::new(src, &toks)).expect("fits");
        let back = decode_reports(&recorded, at_byte(5), Toks::new(src, &toks)).expect("fits");
        let back = super::decode_goal(&super::encode_goal(&goal, &rel), &abs).expect("fits");
        let back = super::decode_goal(&super::encode_goal(&goal, &rel), &abs).expect("fits");
        let blank = DeclReport::new(String::new(), d.kind, d.span, Status::Rejected);
        let brought = match gl.kernel {
        let bytes = bytes.as_str()?.chars().map(|c| u8::try_from(c).ok());
        let bytes = bytes.collect::<Option<Vec<u8>>>()?;
        let came = |it: ItemRef| before.items.binary_search(&it).is_ok();
        let far = encode_reports(std::slice::from_ref(&d), at_byte(2));
        let gl = table.get(row);
        let goal = crate::report::Goal {
        let goals = (d.get("goals")?.as_array()?.iter())
        let holed = d.get("holed")?.as_bool()?;
        let huge = ReportJson(serde_json::json!([{
        let inside = decode(&recorded, 6, src).unwrap_err();
        let line = |u: &crate::message::Import| json!([u.path, u.behind_package, u.names]);
        let memory = d.get("memory")?.as_array()?;
        let mentions = d.errors.iter().map(|e| {
        let met = (had.get_mut(&(r.name.clone(), r.span))).and_then(|at| at.pop_front());
        let metas = d.get("metas")?.as_array()?;
        let moved = "-c\nf : ∀ x\n";
        let mut bytes = None;
        let mut d = DeclReport::new(
        let mut d = DeclReport::new(
        let mut d = DeclReport::new(
        let mut goal = goal;
        let mut pack = crate::records::Pack::read(path, module, library).0;
        let mut recorded = encode_reports(std::slice::from_ref(&d), at_byte(0));
        let mut report = DeclReport {
        let nowhere = crate::span::Relative::Bytes(0, 0);
        let nowhere = crate::span::Relative::Bytes(0, 0);
        let odd = ReportJson(serde_json::json!([{"name": "f"}]));
        let of_each_kind = |at: Span| NoteKind::ALL.map(|kind| Note::new(at, kind, "a note"));
        let opened: Vec<Value> = g.opened.iter().map(entry).collect();
        let place = match (place.placed(), place.relative_to(extent.origin())) {
        let place = match (Span { start, end }).placed() {
        let place = Span { start, end };
        let raw = crate::token::lex(src).expect("lexes");
        let raw = crate::token::lex(src).expect("lexes");
        let read = || -> Option<(Signature, Vec<crate::elab::error::ElabError>)> {
        let record = |r: &crate::report::RecordInScope| {
        let recorded = encode_reports(std::slice::from_ref(&d), at_byte(5));
        let recorded = encode_reports(std::slice::from_ref(&d), at_byte(5));
        let records: Vec<Value> = g.records.iter().map(record).collect();
        let refused = d.get("refused").is_some();
        let rel = |at: Span| serde_json::json!([at.start, at.end]);
        let reports: Vec<DeclReport> = crate::wire::value_moving(&bytes, Some(Box::new(moving)))?;
        let same = decode(&recorded, 5, src).expect("fits where it was");
        let Saved(path, [module, library], made) = self;
        let Some(at) = amiss.iter().position(|d| d.name == bare.name) else {
        let span = crate::span::Relative::of_json(v).and_then(|rel| rel.at(origin));
        let span = crate::span::Relative::of_json(v)?.at(Default::default())?;
        let span = span.filter(|s| tk.is_a_place(*s));
        let spans = || positions(d);
        let src = "-- c\nf : A\n";
        let src = "-- c\nf : ∀ x\n";
        let src = "f : A\n";
        let started = std::time::Instant::now();
        let stats = PackStats {
        let steps = d.get("steps")?.as_array()?;
        let toks = crate::layout::layout(src, raw).expect("lays out");
        let toks = crate::layout::layout(src, raw).expect("lays out");
        let wrapped = decode(&far, u32::MAX - 2, src).unwrap_err();
        library: &str,
        made.iter().for_each(|it| pack.remove(it));
        match &self.promised {
        match e {
        match pack.is_empty() || pack.save(path).is_err() {
        met_before_a_stop: false,
        module: &str,
        name: opt_str(v.get("name")?)?,
        None => decoded.ok_or_else(|| "its report is not in this build's form".to_string()),
        None => json!([s.glued, s.normal, s.cut]),
        None => None,
        NoRecord::Unrecordable(why)
        NoRecord::Unrecordable(why.to_string())
        normal: opt_str(a.get(1)?)?,
        normal_note: opt_str(v.get("normal_note")?)?,
        nth[at] = n;
        o["beside"] = json!([opened, g.opened_left_out, records]);
        o["counted"] = true.into();
        o["left_blank"] = true.into();
        o["projections"] = all.iter().map(|p| json!([p.variable, p.labels])).collect();
        o["stated_from"] = json!(g.stated_from);
        o["unfolding"] = json!(g.unfolding);
        o["uses"] = g.uses.iter().map(line).collect();
        of.as_array().into_iter().flatten()
        Ok(bytes)
        Ok(self.stats)
        opened: entries(beside.get(0)?)?,
        opened_left_out: u32::try_from(beside.get(1)?.as_u64()?).ok()?,
        Origin { byte, ticket: 0 }
        out.push(report);
        parts: Default::default(),
        path: std::path::PathBuf,
        probe: None,
        projections: opt(&v["projections"], |all| {
        reads,
        recorded.0[0]["toil"][1] = serde_json::json!("many");
        records: (beside.get(2)?.as_array()?.iter())
        report.notes = report.noted.iter().map(Note::spelled).collect();
        report: report.unwrap_or_else(|| encode_reports(decls, origin)),
        return Some(Err(
        return Some(Err("the refusal was worded with less room for terms".into()));
        return Some(Vec::new());
        return;
        row["mentions"] = mentions.collect();
        row["signature"] = d.signature.name().into();
        rows,
        rows.sort_by_key(|d| d.span.start);
        s.relative_to(origin).unwrap_or(nowhere).json()
        self.dirty || self.pack.overgrown()
        shows: (v.get("shows")?.as_array()?.iter())
        signature: crate::report::Signature::Admitted,
        Some([place.start, place.end])
        Some([place.start, place.end])
        Some(at) => Some(encode_refused(decls, &extent, at).ok_or(
        Some(stated) => json!([s.glued, s.normal, s.cut, stated]),
        Some(why) => Err(why),
        span
        span.is_a_place_of(src, tickets).then_some(span)
        span: abs(v.get("span")?)?,
        stated: a.get(3).map_or(Some(None), opt_str)?,
        stated_from: opt(&v["stated_from"], lines)?.unwrap_or_default(),
        stated_lines: opt(v.get("stated_lines")?, lines)?,
        std::rc::Rc::new(std::cell::Cell::new(false)),
        true => String::new(),
        unfolded_lines: opt(v.get("unfolded_lines")?, lines)?,
        unfolding: v.get("unfolding").map_or(Some(Vec::new()), lines)?,
        unreachable!("a list of reports is encoded as a list")
        unreachable: opt_str(v.get("unreachable")?)?,
        use crate::artifact::NotWritten as W;
        use crate::elab::KernelRef;
        use crate::report::{Note, NoteKind};
        uses: (v["uses"].as_array().into_iter().flatten())
        v => f(v).map(Some),
        v.as_array()?;
        Value::Null => Some(None),
        Value::Null => Some(None),
        Value::String(s) => Some(Some(s.clone())),
        waiting: (v.get("waiting")?.as_array()?.iter())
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
        })
        })
        })
        })
        })
        }));
        });
        });
        })?,
        })?,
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
        }]));
    #[cfg(test)]
    #[test]
    #[test]
    #[test]
    #[test]
    (encode, lists): (crate::artifact::ItemEncoder, &antt_text::binary::NodeLists),
    (list(&reports.0).flat_map(|d| list(&d["goals"]))).any(|g| g.get("counted").is_some())
    (rows.as_array()?.iter())
    (stands_by_its_signature(d).then(|| d.clone())).or_else(|| d.stands_in_refused().then(bare))
    )
    ) -> (PackFile, Option<String>) {
    )))
    );
    .map_err(|e| {
    // (a row that the list lacks would come after those at its place that the list has; the list of a line that this build wrote lacks none)
    // (every line of the record of the runs without `--allow-holes`)
    // (most goals have neither list, and then no key)
    // (Of two rows with one name at one place each is met once, in their order.)
    // (the first position that does not fit, in words: the decoding below stops at it)
    // (told from the text's beginning, which every place can be)
    // (whoever calls has seen to it that no place lies before the origin)
    // a member declared in a `module _` block of ANOTHER file cannot be recorded: rows keep a block's
    // An install admits what this blob decodes to unchecked, so it is
    // last token) or among its own tickets — checked, not assumed: both are part of the group's key, so a position in
    // number but not its file, and on install the number would denote a block of THIS file. None is known
    // position must lie within the group's own text (`extent`: its first byte to the end of its
    // read the way an install reads it before it can reach a pack.
    // them is a position of the same thing wherever the group stands at a later install
    // what the report encoding leaves out must BE empty for an admitted group, and every
    /// ([`crate::elab::Table::entered_since`])
    /// (`crate::session::FaultAt::PackNotReadBack`)
    /// A declaration's toil comes back from its record as it went in: a number, or null where no task reported one. A record
    /// A goal's stated type in lines, and a hypothesis's type in lines, come back from the record as they went in.
    /// A group's report goes into its record with positions relative to the group's first byte
    /// a mark of the elaborator's table: the group's rows are those entered since it
    /// admitted group — encoding the record (items, report, rows)
    /// always 0: a record whose install fails is declined, and its group is elaborated
    /// and comes back at the group's first byte now; a position that, moved there, is no range of
    /// and it holds more than twice as many (`crate::records::Pack::overgrown`). Asked when the
    /// and the records and bytes it then holds
    /// and the words say which position (printing it would slice the text there).
    /// file's groups are through.
    /// finding a record and validating its reads (and printing the per-group cache-debug notes,
    /// for this crate's tests: [`PackFile::save`] answers as if the pack's own read-back had refused it
    /// groups installed from a record this run
    /// In a run under `--allow-holes`: `session::key_prefix` of the same options without the flag.
    /// its encoded items did not read back as the checked ones (`antt_text::binary::read_back`), or
    /// its rows are ones an install would refuse (`crate::artifact::interface_of`): a bug in antt's
    /// of a group that was promised: its row, and the items that came with the promise, in their order
    /// old (`crate::records::Pack::marks_due`)
    /// per group, after it: digesting its items' traces, sealing its reads, and — for an
    /// per group, before it: computing its key and scope reads,
    /// reading and decoding the pack when the file's check starts
    /// records do not carry a group like this one, or its items do not encode
    /// records made and put in the pack this run
    /// Takes those records out of the file again. If nothing is left, or that fails, the file is removed.
    /// The bytes [`PackFile::save`] would write, for someone else to write them; `None` if it would
    /// the file's text on character boundaries, or does not fit 32 bits, makes the record unused
    /// the kernel items that the group has brought ([`crate::elab::Table::came_since`])
    /// the key that the group in hand has by that prefix
    /// The pack at `path` for `module` of `library` — empty when there is none or it is not
    /// the pack's write at the end of the file (pruning, encoding, writing), when it was written;
    /// the place of the pack, in a directory below the cache, that lent its records to this one: as text for a message
    /// the same, if the pack has a record under it and none under the run's own key
    /// this run added a record to the pack or took one out, or installed one after a mark was found
    /// usable (`why` then says so, for the cache-debug line).
    /// what this run spent on the pack, for the cache-debug line ([`PackStats`])
    /// What was solved late and the dearest calls of tactics come back from a record at the group's place now.
    /// where [`PackFile::save`] notes what it has written
    /// Where a group begins whose first byte is this one, and which has no ticket.
    /// Whether [`PackFile::save`] is to write: the pack is dirty, or this run used some of its records
    /// which fire only when this accounting is itself shown)
    /// whose toil is neither is not used.
    /// with the write's time, record count and size filled in when it wrote.
    /// write nothing.
    /// Write the pack back if it is [`PackFile::to_be_written`]. Returns the run's [`PackStats`],
    /// writer or reader, never the user's
    [String; 2],
    abs: &dyn Fn(&Value) -> Option<Span>,
    antt_text::binary::read_back_with(lists, &blob, source, &items, &data_sig, own_prefix)
    at: [usize; 3],
    at: [usize; 3],
    before: &Before,
    crate::hash::fit(&mut blob);
    crate::wire::value_of::<Vec<DeclReport>>(&bytes)?;
    d.status == Status::Axiom
    d.status == Status::HasHoles
    d.status == Status::Rejected
    d.status == Status::Skipped
    decls: &[DeclReport],
    decls: &[DeclReport],
    decode_reports_with(r, &abs).ok_or_else(|| {
    decode_reports_with(r, &abs).ok_or_else(|| {
    decode_skipped(r, decode_reports_over(r, src, tickets)?, &fits)
    decode_skipped(r, decode_reports_unplaced(r)?, &|_| true)
    extent: &crate::incr::key::Extent,
    extent: crate::incr::key::Extent,
    file: crate::scope::FileId,
    fits: &dyn Fn(Span) -> bool,
    fn a_records_goal_keeps_its_stated_lines() {
    fn a_records_report_comes_back_at_its_new_place_or_not_at_all() {
    fn a_records_report_keeps_its_toil() {
    fn a_records_report_keeps_the_dearest_calls() {
    fn at_byte(byte: u32) -> Origin {
    fn from(why: &str) -> NoRecord {
    fn from(why: String) -> NoRecord {
    fn list(of: &Value) -> impl Iterator<Item = &Value> {
    fn rows<'t>(&'t self, table: &'t crate::elab::Table) -> &'t [crate::ast::GlobalId] {
    for &row in before.rows(table) {
    for (at, d) in rows.iter().enumerate() {
    for (d, row) in reports.iter_mut().zip(rows) {
    for (n, r) in resting.into_iter().enumerate() {
    for (row, d) in rows.iter_mut().zip(decls) {
    for bare in without.iter_mut().filter(|d| d.stands_in_refused()) {
    for d in &mut decls {
    for d in decls {
    for d in r.0.as_array()? {
    g: &Globals,
    if !(g.opened.is_empty() && g.opened_left_out == 0 && g.records.is_empty()) {
    if !g.stated_from.is_empty() {
    if !g.unfolding.is_empty() {
    if !g.uses.is_empty() {
    if !r.0["at"].is_null() && r.0["at"] != json!(at) {
    if g.counted {
    if g.left_blank {
    if let Some(all) = &g.projections {
    if line.is_empty() {
    if r.0["room"].as_u64() < Some(crate::session::room_for_terms()) {
    if resting.is_empty() {
    key: antt_text::hash::Digest,
    keyed.sort_by_key(|(n, d)| (d.span.start, *n));
    let (extent, written) = (
    let a = v.as_array()?;
    let abs = |v: &Value| -> Option<Span> {
    let abs = |v: &Value| -> Option<Span> {
    let abs = |v: &Value| crate::span::Relative::of_json(v)?.at(Default::default());
    let bare = || DeclReport {
    let beside = v.get("beside").unwrap_or(&nothing);
    let bytes = crate::wire::bytes_moving(&decls, Some(Box::new(moving)))?;
    let bytes = r.0.get("refused")?;
    let data_sig = |d: DataId| table.data_sig(d).cloned();
    let datas: Vec<DataId> = (before.items.iter())
    let decoded = decode_reports_with(r, &abs);
    let entries = |list: &Value| {
    let entry = |e: &crate::report::Entry| {
    let fits = |at: Span| at.is_a_place_of(src, tickets);
    let items = group_items(g, before).ok_or("the group's items admit no dependency order")?;
    let lines = |list: &Value| {
    let members = before.rows(table);
    let misplaced = std::cell::RefCell::new(None);
    let moving = move |[start, end]: [u32; 2]| {
    let moving = move |[start, end]: [u32; 2]| {
    let mut blob = (encode.0)(lists, source, &items, &data_sig)
    let mut decls = decls.to_vec();
    let mut had: crate::hash::Map<(String, Span), std::collections::VecDeque<usize>> =
    let mut keyed: Vec<(usize, DeclReport)> = nth.into_iter().zip(rows.drain(..)).collect();
    let mut nth = vec![usize::MAX; rows.len()];
    let mut o = json!({
    let mut out = Vec::with_capacity(r.0.as_array()?.len());
    let names = |list: &Value| -> Option<Vec<String>> {
    let noted = written.clone();
    let nothing = json!([[], 0, []]);
    let nowhere = crate::span::Relative::Bytes(0, 0);
    let origin = extent.origin();
    let own = crate::artifact::Own::of(before.items.iter().copied());
    let plain = |e: &crate::elab::error::ElabError| {
    let promised = before.promised.iter().flat_map(|(_, items)| items);
    let read = || {
    let refused = report.is_some() && !decls.iter().any(|d| d.assumed);
    let rel = |s: Span| {
    let report = match refused_at {
    let ReportJson(Value::Array(mut rows)) = encode_reports(decls, origin) else {
    let rows = r.0.as_array().map_or(&[][..], |rows| rows);
    let rows = Rows::of_group(
    let rows: Value = serde_json::from_str(line).ok()?;
    let rows: Vec<Value> = (decls.iter())
    let scope = scope_globals;
    let since = crate::artifact::module_items(g, &own, &|_| None).ok()?;
    let source = antt_text::binary::Source::of(g);
    match &s.stated {
    match misplaced.into_inner() {
    match rows.is_empty() {
    match v {
    match v {
    mut reports: Vec<DeclReport>,
    NotReadBack(String),
    o
    Ok(Record {
    Ok(reports)
    origin: crate::span::Origin,
    origin: crate::span::Origin,
    own_prefix: &str,
    pub bytes: usize,
    pub decls: usize,
    pub dirty: bool,
    pub dropped: usize,
    pub fn bytes(mut self) -> std::io::Result<Option<Vec<u8>>> {
    pub fn open(
    pub fn save(mut self) -> std::io::Result<PackStats> {
    pub fn to_be_written(&self) -> bool {
    pub installed: usize,
    pub items: Vec<ItemRef>,
    pub kind: crate::report::DeclKind,
    pub lookup_micros: u64,
    pub made: usize,
    pub make_micros: u64,
    pub name: String,
    pub on_axioms: Vec<String>,
    pub on_holes: Vec<String>,
    pub open_micros: u64,
    pub pack: crate::records::Pack,
    pub path: std::path::PathBuf,
    pub promised: Option<(crate::ast::GlobalId, Vec<antt_terms::syntax::DefId>)>,
    pub records: usize,
    pub rows: crate::elab::RowMark,
    pub save_micros: u64,
    pub span: Span,
    pub stats: PackStats,
    pub std::path::PathBuf,
    pub written: bool,
    pub(crate) fn take_back(&self) -> std::io::Result<()> {
    pub(crate) found_without_the_flag: Option<crate::records::RecordKey>,
    pub(crate) key_without_the_flag: Option<crate::records::RecordKey>,
    pub(crate) lent_by: Option<String>,
    pub(crate) prefix_without_the_flag: Option<Vec<u8>>,
    pub(crate) saved: Option<AllSaved>,
    pub(crate) spoiled: bool,
    r: &ReportJson,
    r: &ReportJson,
    r: &ReportJson,
    r: &ReportJson,
    r: &ReportJson,
    r: &ReportJson,
    reads: std::sync::Arc<[crate::records::Read]>,
    refused_at: Option<[usize; 3]>,
    ReportJson(keys_sorted(Value::Array(
    ReportJson(keys_sorted(Value::Array(rows)))
    rows.extend(keyed.into_iter().map(|(_, d)| d));
    scope_globals: &crate::scope::GlobalTable,
    Some(crate::report::Shown {
    Some(Goal {
    Some(out)
    Some(promised.map(|d| ItemRef::Def(*d)).chain(since).collect())
    Some(read().ok_or_else(|| "its refusal does not read back".to_string()))
    Some(ReportJson(keys_sorted(json!({
    src: &str,
    src: &str,
    stands_by_its_signature(d) || (d.stands_in_refused() && d.goals.is_empty())
    std::iter::once(d.span)
    table: &crate::elab::Table,
    tickets: usize,
    tickets: usize,
    tk: crate::scope::Toks<'_>,
    true
    Unrecordable(String),
    use crate::records::ReportJson;
    use crate::report::Signature;
    use crate::report::{Entry, EntryKind, Face, Goal};
    use crate::scope::Toks;
    use crate::session::{DeclReport, Status};
    use crate::span::{Origin, Span};
    use crate::span::{Placed, Relative};
    use super::{decode_reports, encode_reports};
    Vec<crate::records::RecordKey>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }))))
    });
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
#[cfg(test)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug, Default, Clone, Copy)]
) -> Option<ReportJson> {
) -> Option<Result<Vec<DeclReport>, String>> {
) -> Option<Vec<DeclReport>> {
) -> Result<Record, NoRecord> {
) -> Result<Vec<DeclReport>, String> {
) -> Result<Vec<DeclReport>, String> {
) -> Result<Vec<DeclReport>, String> {
) -> Result<Vec<DeclReport>, String> {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`crate::artifact::take_on_trust`), its table
//! [`crate::session`] decides WHEN (key found, every read holds); this file is the HOW.
//! by its signature: [`stands_by_its_signature`]), and INSTALLING a record in
//! making a [`Record`] of a group this run elaborated and admitted (or, under `--allow-holes`, holds
//! place of elaborating a group: its kernel items, admitted on trust
//! rows, its report re-anchored to where the group now stands.
//! The REUSE RULE's two halves (crate::incr; design note "Per-declaration reuse within a file"):
/// (`--allow-holes`), and all its report holds beyond an admitted one's is the goals of plain
/// [`decode_reports_over`] where the module's source is not at hand: each position is read, and held to nothing. For a listing of what a checked
/// [`decode_reports`] for reports whose positions count bytes of `src`, a module's whole source, or are among the first `tickets` tickets of its
/// [`decode_reports`]'s walk over the encoding, positions read by `abs`.
/// [`decode_skipped_over`] where the module's source is not at hand, as [`decode_reports_unplaced`].
/// [`encode_reports`] of declarations that were plainly skipped ([`is_plainly_skipped`]): with how far each one's signature got, and for each of its errors the place, the name and
/// `null` or a string; `None` for anything else.
/// `null` or what `f` reads; `None` when `f` refuses it.
/// `own_prefix` is the module's kernel-name prefix, which an install
/// `reports`, which were read from `r` as those of admitted declarations are, with what [`encode_skipped`] put beside them; `fits`: whether a place is one of the module's.
/// a declaration is elaborated again every run.)
/// A file's record pack as a session holds it: where it lives, its contents, and whether it is to
/// A pack that was saved with records which this run made: where it lies, its module and library, and their keys.
/// A plain hole's goal ([`stands_by_its_signature`]), its position put through `rel`.
/// a refused declaration.
/// an install holds those against the text the same way, `crate::records::Rows::sites_fit`.)
/// another hole. Any other gets the row that a run gives an admitted declaration of a module which it has loaded for its holes.
/// be written back ([`PackFile::to_be_written`]).
/// binary form and read back (`antt_text::binary::read_back`), its rows, its reports;
/// boundaries nor a ticket of its table ([`crate::scope::Toks::is_a_place`]). A report's positions are turned into lines and
/// build that has those on); and a record pack, like an artifact's notes line, is only as honest as
/// can differ widely from a run of this file's own: docs/tooling.md, admission order), what was solved late, the dearest calls of tactics and the elaborator's own work
/// columns by slicing the text there ([`crate::span::LineMap::line_col`]), which for an offset
/// counted anywhere here: the reads the scope checker and the elaborator record DURING a group's
/// declaration as kernel and elaboration time; a declined one's to nothing).
/// declaration that was not admitted is checked anew in every run: a skip with a goal, an obligation or a note (which may quote another declaration's refusal), or one that needs what is derived from
/// declared have their rows still empty, and the caller has the kernel withdraw whatever of the
/// Each row of `without`, a file's rows with no body, that stands in refused makes way for the row of its name in `amiss`, which has the refusal. False: one has none.
/// elaboration, and an install's own time (a successful one's is charged to the group's first
/// Every source position that a report holds.
/// file states ([`crate::artifact::Header::json`]), never for a report whose places are turned into lines and columns.
/// group's own text, and which of its nodes stands at which of its tickets, are part of its key), its step counts and peak store bytes (the recording run's — which, for a record another module's run wrote,
/// has holes (or is a member of a `mutual` block that has), stands in by its signature
/// holes. (A probe `{! e !}` keeps an error as data, an undetermined implicit an obligation, of the declaration's or under a goal: such
/// in an order they can be admitted again one by one.
/// inside a character or past the end names another place (and fails a debug assertion in a
/// it.) Empty, and not `[]`, if there is none. No checked file holds this. It is for the module's line in the record of what
/// items, globals and reports.
/// its errors is the plain refusal of such a mention ([`ElabError::of_a_name_that_was_not_admitted`]), and its report holds nothing else beyond an admitted one's. Any other
/// keeps.
/// lists the rows that such a run has of the module on EVERY road, in the report's order: those that are not simply admitted (a hole's, an axiom's), and those under which a hole stands. (A run
/// moved to `origin`, does not fit 32 bits or is neither a range of the file's text on character
/// Of `decls`, the rows of a module that states a hole or rests on one, as a run under `--allow-holes` has just given them: what each rests on that has no body, as one line of JSON. It
/// One file's record-pack accounting for a run, reported under `ANTT_CACHE_DEBUG`. Not
/// Puts `resting` into `rows`, a module's rows as its line's other strings gave them, and puts all in order: by place, and at one place by `resting`, which has the order of the report that
/// record's items went in, and elaborates the group instead.
/// report holds nothing beyond an admitted one's.
/// requires of every item and the read-back therefore does too. With `refused_at`, where the group begins in the text: the record of a refusal that is kept ([`is_refused_by_tactics`]).
/// say its line: then `at`, where the group begins, is kept too. `None`: a place lies outside the group, or the report holds what is not carried.
/// span and notes (each its place, its kind's key and its words) RELATIVE to where the group begins (re-anchored at install: exact, since the
/// stored; `depends_on_holes` and `depends_on_axioms` are settled per run by the session's post-pass, never stored.
/// table (what a checked artifact keeps of its declarations that stand by their signatures).
/// that made the module from source also has a row for each other admitted declaration; a run that loaded it has not: so those are left out, and the line is the same whichever run makes
/// the arena.
/// The kernel items a group added (definitions, data declarations and records from `before` up)
/// the line was made of. (A host may declare two things at one place.) A declaration that has a row already, by name and place, is told what it rests on: one with a hole can rest on
/// The record of a group this run elaborated and ADMITTED: its items encoded in antt-text's
/// The report of a group that gets a record, encoded for it: per declaration its name, kind,
/// The report of a record that keeps a refusal: `decls` as bytes, a character for each, their tickets counted from the group's first. A place in the text is kept as it is, since words may
/// The reports of an installed group, back from [`encode_reports`]'s form with positions moved
/// then its goals, and whether it is an axiom. None of these kinds has errors, obligations or unadmitted dependencies, so none are
/// to `origin` (where the group begins now, in the file `tk` views) and the wall-clock counters
/// was judged, under whose deep mark it cannot have moved.
/// What [`encode_refused`] wrote, for the group that begins at `origin` now, and `at` in the text. `None`: the record keeps no refusal.
/// What [`encode_resting`] wrote. Each place is one of the module's, whose source is `src` and which has `tickets` tickets. `None`: it is not in this build's form.
/// What [`encode_skipped`] wrote, read as [`decode_reports_over`] reads. Each report that comes out is of a declaration that was plainly skipped.
/// What a run under `--allow-holes` says that a declaration rests on ([`DeclReport::depends_on_holes`], [`DeclReport::depends_on_axioms`]), with what tells the declaration.
/// What the holes line of a checked file has of `d`, if anything: its report, if it has holes; its name and place, if it stands in with its body refused. (The refusal's words are in no file.)
/// Where a group's tables stood before it was admitted: what "the group's own" means for its
/// Whether a declaration is an axiom as a record or an artifact carries one: the kernel holds it by its signature alone, and its
/// Whether a declaration is one a record or an artifact carries although it is not admitted: it
/// Whether a declaration was PLAINLY SKIPPED, as a checked file keeps one: it was not checked to its end because it mentions names that were not admitted, each of
/// Whether a declaration was refused by tactics that found no proof or met a bound of their own, and its report holds nothing else beyond an admitted one's: the refusal that a record
/// Whether a goal of `reports` ([`encode_reports`]) was only counted.
/// Whether a row is one that [`for_the_holes_line`] gives.
/// whoever wrote the cache directory. (The rows a record re-enters carry declaration sites too:
/// Why a group gets no record; nothing is cached for it and it is elaborated again next run.
/// Why a record was NOT installed ([`crate::session`]'s install). The names that the group had
/// with their places relative likewise, its metavariable counters, its auxiliary definitions with nothing printed of them, whether it stands in by its signature, and
/// words say why) when the encoding is not the one this build writes, or when a position in it,
/// zero (the caller charges the install's time). `Err` (the record is then not used, and the
fn decode_goal(v: &Value, abs: &dyn Fn(&Value) -> Option<Span>) -> Option<crate::report::Goal> {
fn decode_reports_with(
fn decode_shown(v: &Value) -> Option<crate::report::Shown> {
fn decode_skipped(
fn encode_goal(g: &crate::report::Goal, rel: &dyn Fn(Span) -> Value) -> Value {
fn encode_refused(
fn encode_shown(s: &crate::report::Shown) -> Value {
fn opt<T>(v: &Value, f: impl Fn(&Value) -> Option<T>) -> Option<Option<T>> {
fn opt_str(v: &Value) -> Option<Option<String>> {
impl Before {
impl From<&str> for NoRecord {
impl From<String> for NoRecord {
impl PackFile {
impl Saved {
mod tests {
pub enum NoRecord {
pub fn decode_reports(
pub fn decode_reports_over(
pub fn decode_skipped_over(
pub fn encode_reports(decls: &[DeclReport], origin: crate::span::Origin) -> ReportJson {
pub fn encode_skipped(decls: &[DeclReport], origin: crate::span::Origin) -> ReportJson {
pub fn group_items(g: &Globals, before: &Before) -> Option<Vec<ItemRef>> {
pub fn is_an_axiom(d: &DeclReport) -> bool {
pub fn is_plainly_skipped(d: &DeclReport) -> bool {
pub fn make_record(
pub fn stands_by_its_signature(d: &DeclReport) -> bool {
pub struct Before {
pub struct Declined(pub String);
pub struct PackFile {
pub struct PackStats {
pub(crate) fn counts_goals(reports: &ReportJson) -> bool {
pub(crate) fn decode_refused(
pub(crate) fn decode_reports_unplaced(r: &ReportJson) -> Result<Vec<DeclReport>, String> {
pub(crate) fn decode_resting(line: &str, src: &str, tickets: usize) -> Option<Vec<Resting>> {
pub(crate) fn decode_skipped_unplaced(r: &ReportJson) -> Result<Vec<DeclReport>, String> {
pub(crate) fn encode_resting(decls: &[DeclReport]) -> String {
pub(crate) fn for_the_holes_line(d: &DeclReport) -> Option<DeclReport> {
pub(crate) fn is_of_the_holes_line(d: &DeclReport) -> bool {
pub(crate) fn is_refused_by_tactics(d: &DeclReport) -> bool {
pub(crate) fn positions(d: &DeclReport) -> impl Iterator<Item = Span> + '_ {
pub(crate) fn with_their_refusals(without: &mut [DeclReport], amiss: &mut Vec<DeclReport>) -> bool {
pub(crate) fn with_what_they_rest_on(rows: &mut Vec<DeclReport>, resting: Vec<Resting>) {
pub(crate) struct Resting {
pub(crate) struct Saved(
pub(crate) type AllSaved = std::sync::Arc<std::sync::Mutex<Vec<Saved>>>;
use antt_formats::rows::AsJson as _;
use antt_terms::globals::ItemRef;
use antt_terms::Globals;
use antt_terms::syntax::DataId;
use crate::artifact::{binder_from_json, binder_json};
use crate::records::{ItemBlob, Record, RecordKey, ReportJson, Rows};
use crate::report::{Note, keys_sorted};
use crate::session::{AuxReport, DeclCounters, DeclReport, DeclSteps, Status};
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
