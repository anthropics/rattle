






















































                                    "bad reads line (a {bytes}-byte blob): {line}"
                                ));
                                b.parse().map_err(|e| format!("bad reads line: {e}"))?;
                                bytes,
                                count: n.parse().map_err(|e| format!("bad reads line: {e}"))?,
                                return Err(format!(
                            .map_err(|e| format!("bad body line: {e}"))?,
                            .map_err(|e| format!("bad unused line: {e}"))
                            .parse()
                            // ("ARD2" and two counts at the least)
                            if bytes < 6 {
                            let bytes: usize =
                            ReadsSection::Complete {
                            return Err(format!("bad unused line: {line}"));
                            }
                            }
                        ""
                        "--@ over-parts\n"
                        "the reads line announces {count} read(s), the blob holds {}",
                        (Some("complete"), Some(n), Some(b), None) => {
                        (Some("incomplete"), None, None, None) => ReadsSection::Incomplete,
                        (val.trim().parse()).map_err(|e| format!("bad directory line: {e}"))?
                        .is_some_and(|rest| rest.starts_with('.'))
                        .map_err(|e| format!("bad declarations line: {e}"))?
                        .ok_or_else(|| format!("bad walked line: {line}"))?;
                        .parse()
                        .strip_prefix(d)
                        .trim()
                        _ => return Err(format!("bad reads line: {line}")),
                        break;
                        h.handles.push(Handle(handle));
                        h.passes.push(row.giving(gives))
                        h.passes.push(Row::covers(text.into(), mark == "pub"))
                        h.tables = [outside.to_string(), whole.to_string()]
                        h.unused.push(Span { start, end });
                        if end < start {
                        kind @ ("item" | "module"),
                        let (public, module) = (mark == "pub", kind == "module");
                        let (start, end) = (place(row[0])?, place(row[1])?);
                        let gives = gives.first().map(|it| it.to_string());
                        let handle = handle.map_err(|e| format!("bad handles line: {e}"))?;
                        let handle = word.parse::<u32>();
                        let row = Row::new(spelling.into(), name.into(), public, module);
                        mark @ ("pub" | "own"),
                        name,
                        reads.len()
                        ref gives @ ..,
                        return Err("bad axioms line: not a list".into());
                        return Err("bad holes line: not a list".into());
                        return Err("bad refused line: an empty list".into());
                        return Err("bad skipped line: not a list, or an empty one".into());
                        return Err(format!("bad handles line: {line}"));
                        return Err(format!("bad unused line: {line}"));
                        return Err(format!("format {v}, this build reads {FORMAT}"));
                        serde_json::from_str(val).map_err(|e| format!("bad axioms line: {e}"))?;
                        serde_json::from_str(val).map_err(|e| format!("bad holes line: {e}"))?;
                        serde_json::from_str(val).map_err(|e| format!("bad refused line: {e}"))?;
                        serde_json::from_str(val).map_err(|e| format!("bad skipped line: {e}"))?;
                        Some(val.split_ascii_whitespace().map(String::from).collect())
                        spelling,
                        val.trim()
                        w.parse::<u32>()
                        }
                        }
                    "a {key} line after the head line, which does not seal it"
                    "the row `{declared}` stands for nothing in the kernel, and neither the skipped line nor the refused line names it"
                    (!self.refused.is_empty()).then(|| Value::from(&self.refused[..]).to_string())
                    (self.interface_line.as_deref()).map(|it| String::from_utf8_lossy(it).into())
                    ));
                    );
                    .and_then(|rest| rest.strip_prefix('.'))
                    .into(),
                    .map_err(|e| format!("damaged: the reads blob: {e}"))?;
                    .push(SeenLine::parse(val).ok_or_else(|| format!("bad {key} line: {line}"))?),
                    // (one line, of two words for each leaf)
                    == Some(spelling);
                    [
                    ] if gives.len() == usize::from(key == "applies") => {
                    _ => return Err(format!("bad covers line: {line}")),
                    _ => return Err(format!("bad exports line: {line}")),
                    _ => return Err(format!("bad {key} line: {line}")),
                    body_len = Some(
                    break;
                    bytes,
                    bytes_alone,
                    declared
                    for row in words.chunks(2) {
                    for word in val.split_ascii_whitespace() {
                    h.axioms = Some(ReportJson(v));
                    h.declarations = val
                    h.directory =
                    h.head = Some((val.to_string(), line_start));
                    h.holes = Some(ReportJson(v));
                    h.imports_written =
                    h.items = (val.trim().parse()).map_err(|e| format!("bad items line: {e}"))?
                    h.natives = Some(val.split_ascii_whitespace().map(String::from).collect())
                    h.part = Some((val.trim().parse()).map_err(|e| format!("bad part line: {e}"))?)
                    h.reads = match (parts.next(), parts.next(), parts.next(), parts.next()) {
                    h.refused =
                    h.shows = (val.trim().parse()).map_err(|e| format!("bad shows line: {e}"))?
                    h.skipped = Some(ReportJson(v));
                    h.source_only = true;
                    h.walked = (walked_on(val).filter(|_| h.walked.is_empty()))
                    if !h.handles.is_empty() {
                    if !v.is_array() {
                    if !v.is_array() {
                    if !words.len().is_multiple_of(2) || !h.unused.is_empty() {
                    if h.refused.is_empty() {
                    if head_alone {
                    if v != FORMAT.to_string() {
                    if v.as_array().is_none_or(Vec::is_empty) {
                    let all = self.rests_on.iter().flatten();
                    let mut parts = val.split(' ');
                    let place = |at: &Span| format!("{} {}", at.start, at.end);
                    let place = |w: &str| {
                    let v = val.trim();
                    let v: Value =
                    let v: Value =
                    let v: Value =
                    let words: Vec<&str> = val.split_ascii_whitespace().collect();
                    nodes,
                    None
                    None
                    None
                    None
                    None
                    out += &own(key);
                    out += if self.over_parts {
                    out.extend(self.imports.iter().map(|it| it.line(key)));
                    out.extend(self.made_under.iter().map(|it| it.line()));
                    out.extend(self.passes.iter().map(|row| line_of_a_row(row, row.public)));
                    ReadsSection::Complete { count, bytes } => format!("complete {count} {bytes}"),
                    ReadsSection::Incomplete => "incomplete".into(),
                    return Err("an interface line before the head line, or a second one".into());
                    return Err(format!(
                    seen_reads = true;
                    Some((mark @ ("pub" | "own"), text)) if !text.contains(' ') => {
                    Some((outside, whole)) if !whole.contains(' ') => {
                    Some(Value::from_iter(all.map(|it| vec![&*it.module, &*it.name])).to_string())
                    Some(Vec::from_iter(self.handles.iter().map(|it| it.0.to_string())).join(" "))
                    Some(Vec::from_iter(self.unused.iter().map(place)).join(" "))
                    steps,
                    version = Some(v.to_string());
                    version = Some(val.trim().to_string());
                    }
                    }
                    }
                    }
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
                    };
                    };
                    };
                "antt-checked" => Some(FORMAT.to_string()),
                "antt-checked" => {
                "antt-source-only" => {
                "axioms" => report(&self.axioms),
                "axioms" => {
                "axioms" if h.axioms.is_some() => return Err("two axioms lines".into()),
                "body" => {
                "content" => h.content = val.to_string(),
                "content" => Some(self.content.clone()),
                "covers" => match val.split_once(' ') {
                "damaged: the directory line claims {} bytes of a {n}-byte body",
                "damaged: the header announces a body of {n} bytes, {} follow",
                "damaged: the list of what the module shows is not the one under its content hash"
                "damaged: the reads line claims {} bytes of a {n}-byte body",
                "damaged: the shows line claims {} bytes of a {n}-byte body",
                "declarations" => Some(self.declarations.to_string()),
                "declarations" => {
                "digest" => h.digest = Some(val.to_string()),
                "digest" if h.digest.is_some() => return Err("two digest lines".into()),
                "directory" => Some(self.directory.to_string()),
                "directory" => {
                "exports" => match val.split_once(' ') {
                "exports" => Some(self.tables.join(" ")),
                "handles" => {
                "handles" => {
                "head" => {
                "holes" => report(&self.holes),
                "holes" => {
                "holes" if h.holes.is_some() => return Err("two holes lines".into()),
                "i" => Led::ByAnItem,
                "import" => (h.imports)
                "import" => {
                "imports-written" => Some(words(&self.imports_written)),
                "imports-written" => {
                "interface" => {
                "items" => Some(self.items.to_string()),
                "items" => {
                "kernel" => h.kernel = val.to_string(),
                "kernel" => Some(self.kernel.clone()),
                "library" => h.library = val.to_string(),
                "library" => Some(self.library.clone()),
                "limits" => h.made_under.push(MadeUnder::parse_line(val)?),
                "limits" => {
                "module" => h.module = val.to_string(),
                "module" => Some(self.module.clone()),
                "n" => Led::ByName,
                "natives" => Some(words(&self.natives)),
                "natives" => {
                "natives" if h.natives.is_some() => return Err("two natives lines".into()),
                "over-parts" => h.over_parts = true,
                "over-parts" => {
                "part" => {
                "passes" => {
                "passes" | "applies" => match val.split(' ').collect::<Vec<_>>()[..] {
                "reads" => Some(match self.reads {
                "reads" => {
                "reads" if seen_reads => return Err("two reads lines".into()),
                "refused" => {
                "refused" => {
                "refused" if !h.refused.is_empty() => return Err("two refused lines".into()),
                "rests-on" => h.rests_on = Some(rested_on(val)?),
                "rests-on" => {
                "rests-on" if h.rests_on.is_some() => return Err("two rests-on lines".into()),
                "seal" => h.seal = val.to_string(),
                "seal" | "antt-source-only" | "why" | "part" | "applies" | "covers" | "head"
                "shows" => Some(self.shows.to_string()),
                "shows" => {
                "skipped" => report(&self.skipped),
                "skipped" => {
                "skipped" if h.skipped.is_some() => return Err("two skipped lines".into()),
                "source" => h.source = val.to_string(),
                "source" => Some(self.source.clone()),
                "unused" => {
                "unused" => {
                "walked" => Some(Vec::from_iter(self.walked.iter().map(Walked::words)).join(" ")),
                "walked" => {
                "why" => h.why = val.to_string(),
                && (stated.iter()).any(|d| {
                (!own_child).then_some(spelling)
                (Ok(steps), Ok(bytes), Ok(nodes)) => Ok(MadeUnder {
                ));
                ));
                .and_then(|i| i.get(key)?.as_array())
                .find_map(|k| row["kind"].get(k)?.as_u64());
                .iter()
                .map_err(|_| "a header line that is not UTF-8".to_string())?
                .map_or(&[][..], Vec::as_slice)
                .trim_end_matches('\n');
                // (checked at once, so that an older format's lines below are not misreported as
                // (names are runs of non-blank characters, so a list with blanks between is unambiguous)
                // (the three kinds stand together, in the rows' order)
                // malformed)
                _ => Err(format!("bad limits line: {val}")),
                _ => own.take(key, val, line)?,
                _ => return None,
                _ => {
                bytes.len() - pos
                continue;
                end: end.parse().ok()?,
                h.directory
                h.interface_line = Some(if with_the_interface { json } else { &[] }.into());
                h.reads.bytes()
                h.shows
                if h.head.is_none() || h.interface_line.is_some() {
                if reads.len() != count {
                let (count, bytes) = (*count, *bytes);
                let (spelling, of) = (row.get(0)?.as_str()?, row.get(1)?.as_str()?);
                let own_child = (of.strip_prefix(self.module.as_str()))
                let reads = ReadsIn::decode(&file[file.len() - bytes..])
                None => name(row),
                Ok(Some(reads))
                out.extend(["--@ ", key, " ", &val, "\n"]);
                pos = end;
                return Err(format!(
                return Err(format!(
                Some(at) => rows.get(at as usize).and_then(name),
                start: start.parse().ok()?,
                | "digest" | "body" => None,
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }),
                }),
                });
                },
                },
                },
            (self.interface())
            )),
            )),
            )),
            )),
            );
            .and_then(|iface| iface["globals"].as_array()))
            .chain(list("modules").iter().filter_map(|row| {
            .chain(self.refused.iter().map(String::as_str))
            .collect();
            .collect();
            .filter(|e| !self.within(*e) || self.bytes_alone && !e.bytes_alone)
            .filter(|it| crate::rows::at_the_blank(it).is_none())
            .filter_map(|row| row.get("spelling")?.as_str())
            .flat_map(|line| line.0.as_array())
            .flatten();
            .interface()
            .iter()
            .map_err(|e| format!("damaged: the list of what the module shows: {e}"))
            .ok_or("a row has no name")?;
            .skipped
            // (by far the longest line: kept as it is, and read when somebody asks: [`Stated::interface`])
            ["steps", n, "bytes", m, "nodes", k] => match (n.parse(), m.parse(), k.parse()) {
            _ => Err(format!("bad limits line: {val}")),
            at: Span {
            by: match *how {
            bytes,
            bytes,
            bytes,
            bytes_alone,
            bytes_alone,
            bytes_alone,
            denotes,
            denotes: Denotes::AMember,
            Denotes::AMember => None,
            Denotes::Item(whole) => Some((whole, false)),
            Denotes::Module(whole) => Some((whole, true)),
            false => body_len.map(Some),
            false => Denotes::Item(whole),
            false => Err(format!("unknown header key {key}")),
            false => format!("{}.{}", self.module, self.name),
            gives: None,
            gives: None,
            if !stated.contains(&declared.as_str()) && !lifted {
            if h.head.is_some() && !matches!(key, "digest" | "body") {
            if let Some(json) = bytes[pos..end].strip_prefix(b"--@ interface ") {
            if let Some(val) = val {
            let (key, val) = rest.split_once(' ').unwrap_or((rest, ""));
            let declared = match owner {
            let end = line_end(bytes, pos);
            let lifted = row["kind"] == "lifted"
            let line = std::str::from_utf8(&bytes[pos..end])
            let line_start = std::mem::replace(&mut pos, end);
            let name = |row: &Value| row["name"].as_str().map(str::to_string);
            let owner = ["con", "field"]
            let rest = &line["--@ ".len()..];
            let val = match key {
            match key {
            module: (*module).into(),
            module: module.to_string(),
            nodes,
            nodes,
            nodes,
            None => Err("no body line".into()),
            None => Err("no digest line".into()),
            None => Err("no head line".into()),
            None => return Err("not an antt checked artifact".into()),
            None if h.source_only => Ok(h),
            public,
            public,
            ReadsSection::Complete { bytes, .. } => *bytes,
            ReadsSection::Complete { count, bytes } => {
            ReadsSection::Incomplete => 0,
            ReadsSection::Incomplete => Ok(None),
            return Err(
            return None;
            self.content = format!("{}+{}", self.content, self.seal);
            Some((d, at)) if *d == head_digest_of(&bytes[..*at]) => Ok(()),
            Some(_) => Err("damaged: the file no longer matches its digest line".into()),
            Some(_) => Err("damaged: the file's head no longer matches its head line".into()),
            Some(_) => Ok(h.with_a_parts_seal()),
            Some(_) if h.axioms.is_none() => Err("no axioms line".into()),
            Some(_) if h.content.is_empty() => Err("no content line".into()),
            Some(_) if h.head.is_none() => Err("no head line".into()),
            Some(_) if h.holes.is_none() => Err("no holes line".into()),
            Some(_) if h.made_under.is_empty() => Err("no limits line".into()),
            Some(_) if h.natives.is_none() => Err("no natives line".into()),
            Some(_) if h.rests_on.is_none() => Err("no rests-on line".into()),
            Some(_) if h.tables[0].is_empty() => Err("no exports line".into()),
            Some(_) if let Some(key) = own.lacks() => Err(format!("no {key} line")),
            Some(d) if *d == digest_of(bytes) => Ok(()),
            Some(Some(n)) if bytes.len() - pos != n => Err(format!(
            Some(Some(n)) if h.directory > n - h.reads.bytes() - h.shows => Err(format!(
            Some(Some(n)) if h.reads.bytes() > n => Err(format!(
            Some(Some(n)) if h.shows > n - h.reads.bytes() => Err(format!(
            Some(v) => return Err(format!("format {v}, this build reads {FORMAT}")),
            Some(v) if v == FORMAT.to_string() => {}
            spelling,
            spelling: text,
            steps,
            steps,
            steps,
            tables,
            true => Denotes::Module(whole),
            true => Ok(()),
            true => self.name.clone(),
            true => Some(None),
            true if !bytes.ends_with(b"\n") => return Err("the head line is cut short".into()),
            true if pos != bytes.len() => return Err("bytes after the head line".into()),
            words.remove(4);
            }
            }
            }
            }
            }
            }
            }
            }))
            },
            },
            },
            };
        &both[..both.len() - self.directory]
        &both[both.len() - self.directory..]
        &bytes[..self.head.as_ref().map_or(0, |(_, at)| *at)]
        &file[self.body_start..file.len() - self.reads.bytes() - self.shows]
        (head_alone, with_the_interface): (bool, bool),
        (list("exports").iter().chain(list("uses")))
        (self.holes.as_ref()).map_or(0, |h| h.0.as_array().map_or(0, Vec::len))
        .collect())
        .map(|(module, name)| RestedOn { module, name })
        .map_or(&[][..], |rows| rows);
        // (a graph holds thousands of heads)
        // (of a head alone, which ends at its `head` line, all is asked that does not go by the body)
        all.push(self);
        all.push(Walked {
        all.split_off(all.len().saturating_sub(MadeUnder::KEPT))
        bytes: &[u8],
        fit(&mut h.imports);
        fit(&mut h.passes);
        for (key, _) in LINE_KEYS {
        for row in rows.iter().filter(|row| stands_for_nothing(row)) {
        format!("--@ limits steps {steps} bytes {bytes}{alone} nodes {nodes}\n")
        format!("--@ {key} {} {outside} {whole}\n", self.module)
        format!("{steps} steps, {exactly}{bytes} bytes and an arena of {nodes} nodes")
        from[..line_end(from, 0)].trim_ascii_end()
        h.body_start = pos;
        if bytes_alone {
        if content_hash(&self.tables[1], list) != as_the_file_states(&self.content) {
        if self.part.is_some() && self.digest.is_some() {
        let [module, start, end, how] = row else {
        let [outside, whole] = self.tables.each_ref().map(|t| t.as_deref().unwrap_or("-"));
        let alone = if bytes_alone { " alone" } else { "" };
        let behind = &bytes[line_end(bytes, self.head_in(bytes).len())..];
        let body_len = match head_alone && h.head.is_some() {
        let both = self.items_body(file);
        let both = self.items_body(file);
        let bytes_alone = words.get(4) == Some(&"alone");
        let denotes = match module {
        let end = file.len() - self.reads.bytes();
        let exactly = if bytes_alone { "exactly " } else { "" };
        let from = behind.strip_prefix(b"--@ interface ").unwrap_or_default();
        let list = &file[end - self.shows..end];
        let list = |key: &str| {
        let MadeUnder {
        let MadeUnder {
        let MadeUnder {
        let module = parts.next()?;
        let mut all: Vec<MadeUnder> = (earlier.iter().copied())
        let mut body_len: Option<usize> = None;
        let mut h = self;
        let mut out = String::new();
        let mut parts = val.split(' ');
        let mut reads = self.reads_in(file).ok()??;
        let mut seen_reads = false;
        let mut words: Vec<&str> = val.split_ascii_whitespace().collect();
        let no_more = !bytes_alone || bytes == limits.bytes;
        let parsed = || serde_json::from_slice(self.interface_line.as_deref()?).ok();
        let report = |it: &Option<ReportJson>| it.as_ref().map(|it| it.0.to_string());
        let rows = (self
        let shown = self.shows_in(file)?.owned();
        let skipped = self
        let stated: Vec<&str> = (skipped.filter_map(|report| report["name"].as_str()))
        let tables = [parts.next()?, parts.next()?].map(|t| (t != "-").then(|| t.to_string()));
        let words = |all: &Option<Vec<String>>| all.as_deref().unwrap_or_default().join(" ");
        match &self.denotes {
        match &self.digest {
        match &self.head {
        match &self.reads {
        match body_len {
        match LINE_KEYS.iter().any(|it| it.0 == key) {
        match self {
        match self.module.is_empty() {
        match version.as_deref() {
        match words.as_slice() {
        matches!(self.denotes, Denotes::Item(_))
        mut pos: usize,
        mut version: Option<String>,
        None
        None => format!("--@ passes {public} {kind} {spelling} {name}\n"),
        Ok(())
        Ok(self.reads_in(file)?.map(|reads| reads.owned()))
        Ok(shown.into_iter().map(|r| r.read).collect())
        out
        own: &mut dyn OwnLines,
        parts.next().is_none().then(|| SeenLine {
        reads.keep_the_owned();
        ReadsIn::decode(list)
        return format!("--@ covers {public} {spelling}\n");
        Row {
        Row {
        Row { gives, ..self }
        self
        self,
        self.interface.get_or_init(parsed).as_ref()
        self.skipped.is_some() || !self.refused.is_empty()
        self.whole().filter(|it| it.1).map(|it| it.0)
        serde_json::from_slice(self.interface_line.as_deref()?).ok()
        serde_json::from_str(line).map_err(|e| format!("bad rests-on line: {e}"))?;
        Some(gives) => format!("--@ applies {public} {kind} {spelling} {name} {gives}\n"),
        Some(reads)
        Stated::default().parsed_on(None, bytes, 0, (false, true), &mut ())
        steps == limits.steps && bytes <= limits.bytes && no_more && nodes <= limits.nodes
        while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self;
        } = self;
        } = self;
        })
        });
        };
        };
        };
        };
    #[default]
    ) -> Result<Stated, String> {
    /// ([`SeenLine::tables`])
    /// ([`Stated::interface`]): few modules that are left unopened are asked
    /// (`--@ holes`, format 17), encoded; `None` for a source-only marker, which has no such line
    /// (`--@ shows`, format 26; [`Stated::parsed_shows`])
    /// (`antt_elab::scope::Scoper::with_given_children`). The children are asked for anew in every run and held against
    /// (`Header::sites_fit` refuses such a file).
    /// [`crate::envelope::seal_of`] (`--@ seal`, format 98)
    /// [`Stated::head_intact`]
    /// [`Stated::interface`], parsed anew and not stored: the parsed value takes many times the memory of the line.
    /// [`Stated::parse`] from byte `pos` of `bytes` on: from 0, or from just behind the `head` line. `self` and `version`: what the lines before that gave.
    /// [`Stated::parsed_reads`]); `Incomplete` when the writer did not have them all — then what
    /// [`Stated::parsed_reads`], taken apart where they lie in `file`.
    /// [`Stated::parsed_shows`], taken apart where it lies in `file`.
    /// [`Stated::parsed_shows`].
    /// `count` reads, encoded ([`crate::reads::encode_reads`]) in the last `bytes` bytes of the body region
    /// `line` is the whole line, `val` what stands behind its `key`.
    /// A part's content hash covers its table alone. A run tells one part from another by that and the seal together.
    /// a source-only mark rather than an artifact
    /// a source-only mark's reason (`NotWritten`, debug-printed)
    /// a source-only marker, which has no such line
    /// and of all its rows. What a run holds its readers' lines to while the module is unopened
    /// artifact at all, not as bytes this build cannot read back. Damage inside the list is found by
    /// As `ListedAxiom::whole_name`.
    /// but for this run's limits, and has the same bytes but for these lines: this entry, and before it those of `earlier` that
    /// declarations those are.
    /// did not have them all, `Err` when the blob is malformed or holds another number than the
    /// direct imports: module name and, where this module's scope check went through its table, the table's hash
    /// hash, which is made of it ([`content_hash`]) and stands in the file's head: so it can be read from a file of
    /// header line announces.
    /// Holds the interface to the two lines, as the body is held to the holes line and the axioms line, so that nothing comes in unadmitted and unreported: each row that stands for nothing in
    /// How many bytes at the end of the body region are the reads blob (0 when incomplete).
    /// how many bytes of the body region, between the items and the reads, are the list of what the module shows
    /// how many bytes the file's directory takes, which stands behind the items (`--@ directory`, format 45; [`crate::directory`]). A part has
    /// How many declarations the holes line tells of.
    /// how many kernel items the body holds (`--@ items`, format 24): what a run says of a module that it does
    /// how many surface declarations the module admitted (all of them, except in a file in part: [`Stated::in_part`]) — what a
    /// In the words of a message.
    /// interface, items and reads. A file damaged there (edited or cut after writing) fails here and is treated as no
    /// its index there ([`crate::parts::index`])
    /// its name as declared
    /// left out (format 11) — what the import graph is built from without parsing the source
    /// length for a source-only mark, which has no body)
    /// line, and the module no such declaration
    /// line; empty for a source-only marker, which has no such line (an artifact without one is
    /// name. Where a module's children are given and not declared by its `mod` lines, a row spelled like a child is refused
    /// not open
    /// of a PART of a module (`antt_elab::carried`; `--@ part`): which `mod` lines on the way down to the module are not `pub` (`session/tree.rs`, `lines_not_pub`)
    /// of that by name is among the reads (`ReadKind::Named`)
    /// other modules' items, and then how many and in how many bytes at the END of the body
    /// plug-in, or that such a view led into (`led_into`): the `pub` rows, all rows. `None` for any other view: what was asked
    /// refused by [`Stated::parse`])
    /// region (decoded only when `Header::valid_for` needs them — most loads never do — by
    /// run checks the module itself anew ([`Stated::in_part`]), unless the record of what was judged keeps its refusals
    /// says of a module that is taken from its file. antt's tests of a file's validity do not read it
    /// serve a run which this one does not. The newest [`MadeUnder::KEPT`] are kept.
    /// summary counts for a module it loaded
    /// the `--@ interface` line's JSON as bytes, and what it parses to: parsed when first asked for
    /// The `--@ limits` line that states this, with its line end.
    /// the `--@ reads` line: whether the file carries EVERY read this module's groups made of
    /// the axioms that the module's kernel items rest on (`--@ rests-on`, format 52); `None` for a source-only marker
    /// the checksum of the file except this line, as written (`--@ digest`); see [`Stated::intact`]
    /// the checksum of the lines before this one, as written (`--@ head`, format 25), and where the line begins; see
    /// the declaration whose name begins its own.) So a file with neither line has no such row. The writer asks it of what it has written, and both loaders ask it before the rows enter the tables. (A run that leaves the file
    /// the declared names of the module's other declarations that were not admitted (`--@ refused`, format 53): while there is one, the file serves the module's readers alone, and a
    /// the file serves this very budget alone: its check met it, or a module beneath did, where the file is handed to later steps
    /// The file's directory (`antt_elab::by_need`), as bytes.
    /// the hash of its table then (`shallow_exports_hash`), for each view that the scope check went through or handed to a
    /// the hashes of the module's own table (`shallow_exports_hash`; `--@ exports`, format 26): of its `pub` rows,
    /// The head's lines in the file `bytes`, but for the last.
    /// the header but the two lists at its end, of what the module shows and of its reads.
    /// the host's handle for each ticket of a built module's table (`--@ handles`, format 39; `antt_elab::names::NameTable::place`)
    /// The items' part of the body region of `file` (the whole file's bytes): everything after
    /// The JSON of the interface line in the file `bytes`.
    /// the kernel is of a declaration that the `skipped` line or the `refused` line names. (A constructor goes with its data type, a field with its record, a lifted definition with
    /// The kernel items of `file` in antt-text's binary form (a part's: its clusters): [`Stated::items_body`] less the directory behind them.
    /// The key of a line that a file with a body must have, and this one lacks.
    /// the leaves of the header's `use` lines that nothing uses (`--@ unused`, format 37), by their places
    /// the limits that the module was elaborated under (`--@ limits`, format 15), one entry for each
    /// The lines at the top of `bytes`, a whole file. The writer's own lines aren't checked, so it takes files that antt refuses.
    /// The lines of a module's file, for [`crate::envelope::sealed`]. `own`: the writer's own lines under a key, each with its line end.
    /// the module looked at is not known, and no run takes the file
    /// the module's imports AS WRITTEN in its source, in source order, the built-in modules
    /// the module's own content hash (`--@ content`, format 23); empty for a source-only marker; of a part, with `+` and its seal behind it
    /// the modules that the reading of the text's names led to (`--@ walked`, format 34): what `antt_elab::session::ModuleReport::walked`
    /// The most entries a file states.
    /// the name of the module that declares it; empty for a text that is no module
    /// the native extensions whose module the source names (`--@ natives`, format 16); `None` for
    /// The reads that have an owner. `None`: the file does not list its reads, or the list is damaged.
    /// The recorded reads, decoded from the end of `file`'s body region: `Ok(None)` when the writer
    /// the reports of the module's declarations that are axioms (`--@ axioms`, format 41), encoded; `None` for a source-only marker
    /// the reports of the module's declarations that stand in by their signatures, for their holes or with their bodies refused
    /// the reports of the module's declarations that were plainly skipped (`--@ skipped`, format 53; `antt_elab::incr::reuse::is_plainly_skipped`), encoded; `None`: the file has no such
    /// the rows of the module's table under each spelling by which it passes on an item of another module, or a module (`--@ passes`, `--@ applies`), and the texts that a member covers (`--@ covers`)
    /// the session that wrote the file did not record the module's reads
    /// the spelling is a text that is covered by a member
    /// The spellings of the rows of the module's whole table, by the interface line: what it declares at the top level,
    /// The whole name of what it denotes, and whether that is a module.
    /// then it may have reached less there than it reaches where all is whole
    /// these, so the cached file of a module that has children is used as long as no child has taken a row's name.
    /// unopened reads no rows: there the writer's word stands, as for the axioms line.)
    /// What a file states that this run writes over one that stated `earlier`, held in every way
    /// what its `use` lines bring, and the modules that they bring, but for a child of its own brought under its own
    /// What its line gives, if anything, as `Gives` prints it. A row that gives just the module's own levels is there twice, once with `None`.
    /// What the interface line says; `None` if the file has none (a source-only mark) or the line is no JSON
    /// What the module shows its readers (`shows`), decoded from `file`. The list is first held to the module's content
    /// where the body starts: just past the `--@ body N` line that ends the header (the file's
    /// Whether a run under `limits` has this step limit, and at least this much of the two others; of the bytes exactly this much, if the line says `alone`. (Tactics size their work by the steps that are left, so more steps can give another term.)
    /// Whether the file is as it was written, apart from the list of what the module shows: `bytes` is the
    /// Whether the file is of a module that was NOT ADMITTED WHOLE: it holds what was admitted, rows that stand for nothing in the kernel for the rest, and says which
    /// Whether the HEAD of the file, all of its header but the interface line, is byte for byte what its `head` line was
    /// whether the module reached, where the file was written, a module that came as a part (`--@ over-parts`; `antt_elab::carried`):
    /// which the head alone has been held to a digest. `Err`: it is damaged.
    /// whole file, and the digest covers all of it but the digest line and that list ([`digest_of`]): header,
    /// written after. `bytes` is the file, or its head alone. For a run that reads nothing of the file but its head.
    AMember,
    Complete { count: usize, bytes: usize },
    fn lacks(&self) -> Option<&'static str> {
    fn lacks(&self) -> Option<&'static str>;
    fn take(&mut self, key: &str, _: &str, _: &str) -> Result<(), String> {
    fn take(&mut self, key: &str, val: &str, line: &str) -> Result<(), String>;
    fn with_a_parts_seal(mut self) -> Stated {
    for row in words.chunks(4) {
    FORMAT, LINE_KEYS, as_the_file_states, content_hash, digest_of, head_digest_of, line_end,
    Incomplete,
    Item(Arc<str>),
    let (spelling, public) = (&row.spelling, if public { "pub" } else { "own" });
    let kind = if module { "module" } else { "item" };
    let listed: Vec<(String, String)> =
    let mut all = Vec::with_capacity(words.len() / 4);
    let Some((name, module)) = row.whole() else {
    let words: Vec<&str> = line.split_ascii_whitespace().collect();
    match &row.gives {
    Module(Arc<str>),
    Ok((listed.into_iter())
    pub axioms: Option<ReportJson>,
    pub body_start: usize,
    pub bytes: u64,
    pub bytes_alone: bool,
    pub const KEPT: usize = 8;
    pub content: String,
    pub declarations: usize,
    pub denotes: Denotes,
    pub digest: Option<String>,
    pub directory: usize,
    pub fn beside(self, earlier: &[MadeUnder]) -> Vec<MadeUnder> {
    pub fn bytes(&self) -> usize {
    pub fn covers(text: String, public: bool) -> Row {
    pub fn directory_bytes<'a>(&self, file: &'a [u8]) -> &'a [u8] {
    pub fn giving(self, gives: Option<String>) -> Row {
    pub fn head_in<'b>(&self, bytes: &'b [u8]) -> &'b [u8] {
    pub fn head_intact(&self, bytes: &[u8]) -> Result<(), String> {
    pub fn holes_stated(&self) -> usize {
    pub fn in_part(&self) -> bool {
    pub fn in_words(self) -> String {
    pub fn intact(&self, bytes: &[u8]) -> Result<(), String> {
    pub fn interface(&self) -> Option<&Value> {
    pub fn interface_in<'b>(&self, bytes: &'b [u8]) -> &'b [u8] {
    pub fn interface_once(&self) -> Option<Value> {
    pub fn is_an_item(&self) -> bool {
    pub fn items_body<'a>(&self, file: &'a [u8]) -> &'a [u8] {
    pub fn kernel_items<'a>(&self, file: &'a [u8]) -> &'a [u8] {
    pub fn line(&self, key: &str) -> String {
    pub fn line(self) -> String {
    pub fn lines(&self, own: &dyn Fn(&str) -> String) -> String {
    pub fn module(&self) -> Option<&Arc<str>> {
    pub fn new(spelling: String, whole: Arc<str>, public: bool, module: bool) -> Row {
    pub fn owned_reads<'f>(&self, file: &'f [u8]) -> Option<ReadsIn<'f>> {
    pub fn parse(bytes: &[u8]) -> Result<Stated, String> {
    pub fn parse(val: &str) -> Option<SeenLine> {
    pub fn parse_line(val: &str) -> Result<MadeUnder, String> {
    pub fn parsed_on(
    pub fn parsed_reads(&self, file: &[u8]) -> Result<Option<Vec<OwnedRead>>, String> {
    pub fn parsed_shows(&self, file: &[u8]) -> Result<Vec<Read>, String> {
    pub fn reads_in<'f>(&self, file: &'f [u8]) -> Result<Option<ReadsIn<'f>>, String> {
    pub fn row_spellings(&self) -> impl Iterator<Item = &str> {
    pub fn shows_in<'f>(&self, file: &'f [u8]) -> Result<ReadsIn<'f>, String> {
    pub fn states_what_its_rows_lack(&self) -> Result<(), String> {
    pub fn whole(&self) -> Option<(&Arc<str>, bool)> {
    pub fn whole_name(&self) -> String {
    pub fn within(self, limits: MadeUnder) -> bool {
    pub gives: Option<String>,
    pub handles: Vec<Handle>,
    pub head: Option<(String, usize)>,
    pub holes: Option<ReportJson>,
    pub imports: Vec<SeenLine>,
    pub imports_written: Option<Vec<String>>,
    pub interface: std::sync::OnceLock<Option<Value>>,
    pub interface_line: Option<Arc<[u8]>>,
    pub items: usize,
    pub kernel: String,
    pub library: String,
    pub made_under: Vec<MadeUnder>,
    pub module: String,
    pub module: String,
    pub module: String,
    pub name: String,
    pub natives: Option<Vec<String>>,
    pub nodes: u64,
    pub over_parts: bool,
    pub part: Option<u64>,
    pub passes: Vec<Row>,
    pub public: bool,
    pub reads: ReadsSection,
    pub refused: Vec<String>,
    pub rests_on: Option<Vec<RestedOn>>,
    pub seal: String,
    pub shows: usize,
    pub skipped: Option<ReportJson>,
    pub source: String,
    pub source_only: bool,
    pub spelling: String,
    pub steps: u64,
    pub tables: [Option<String>; 2],
    pub tables: [String; 2],
    pub unused: Vec<Span>,
    pub walked: Vec<Walked>,
    pub why: String,
    row["kernel"].get("unadmitted").is_some()
    Some(all)
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The lines of a checked file that any reader goes by. The others are the writer's own, for its cache: they are handed on unread.
/// (`Limits::arena_capacity`).
/// `--@ limits` line; antt-elab's `artifact.rs`, VALIDITY): `antt_terms::store::Limits::max_steps` and
/// `max_bytes` of that run, and how many term nodes its session's arena had room for
/// A header's `--@ reads` line ([`Stated::reads`]).
/// A row of a module's table, as far as the display asks.
/// An axiom that something rests on (`axioms_rested_on`). They are ordered by module, then by name.
/// One `--@ import` or `--@ saw` line: a module that the elaboration looked at.
/// Reports of declarations, in the writer's own form but for these keys of each: `name`, `kind`, `span`, and of an axiom `rests_on`. A record of a refusal has another form.
/// Takes each line whose key is known, and doesn't read it.
/// The `passes`, `applies` or `covers` line of `row`.
/// The axioms that `line` lists, the value of the `rests-on` line of a checked file's head.
/// The limits a run elaborated a module under, as the module's artifact states them (one
/// The modules that `line` lists, the value of the `walked` line of a checked file's head: four words for each. `None`: it is ill made.
/// The reader of a writer's own lines.
/// What a file states of itself.
/// What a row stands for. The kind is kept because a definition and a child of its module may have one whole name.
/// Whether a row of an interface object stands for nothing in the kernel: its declaration was not admitted.
fn walked_on(line: &str) -> Option<Vec<Walked>> {
impl MadeUnder {
impl OwnLines for () {
impl ReadsSection {
impl RestedOn {
impl Row {
impl SeenLine {
impl Stated {
pub enum Denotes {
pub enum ReadsSection {
pub fn line_of_a_row(row: &Row, public: bool) -> String {
pub fn rested_on(line: &str) -> Result<Vec<RestedOn>, String> {
pub fn stands_for_nothing(row: &Value) -> bool {
pub struct MadeUnder {
pub struct ReportJson(pub serde_json::Value);
pub struct RestedOn {
pub struct Row {
pub struct SeenLine {
pub struct Stated {
pub trait OwnLines {
use crate::bytes::fit;
use crate::envelope::{
use crate::reads::{Led, OwnedRead, Read, ReadsIn, Walked};
use crate::span::{Handle, Span};
use serde_json::Value;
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
}
}
}
}
}
}
}
};
