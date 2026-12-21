






































                                    r.span.end as usize,
                                    r.span.start as usize,
                                "range": idx.range_json(
                                "uri": uri,
                                ),
                            "location": {
                            "message": r.message,
                            json!({"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}})
                            LineIndex::new(&text).range_json(span.start as usize, span.end as usize)
                            },
                        "antt lsp: internal error: {what}. That is a bug in the tool, not a mistake in your source. What the editor shows of the file may be out of date until its next change"
                        &format!("internal error: {what}"),
                        Err(_) => {
                        id,
                        INTERNAL_ERROR,
                        json!({
                        Ok(text) => {
                        }
                        }
                        })
                    "antt lsp: {path}: no front end reads this file"
                    "full": true
                    "legend": {"tokenTypes": legend, "tokenModifiers": []},
                    (Some(uri), Some(text)) => self.update(uri, text, Cause::Saved),
                    (Some(uri), Some(text)) => self.update(uri, text.to_owned(), Cause::Changed),
                    (Some(uri), Some(text)) => self.update(uri, text.to_owned(), Cause::Opened),
                    ))],
                    )],
                    .and_then(|cs| cs.last())
                    .and_then(|c| c["text"].as_str());
                    .as_array()
                    .as_str()
                    .collect::<Vec<_>>()
                    .downcast_ref::<String>()
                    .into();
                    .map(str::to_owned)
                    .map(String::as_str)
                    .map(|r| {
                    .or_else(|| p.downcast_ref::<&str>().copied())
                    .or_else(|| uri.and_then(|u| self.docs.get(u)).map(|d| d.text.clone()));
                    .unwrap_or("(no message)");
                    // another file's positions need its text: read it, best effort
                    _ => Vec::new(),
                    _ => Vec::new(),
                    _ => Vec::new(),
                    continue;
                    diagnostics_json(uri, &doc.text, a.as_ref(), &changed),
                    json!({"uri": uri, "range": idx.range_json(span.start as usize, span.end as usize)}),
                    let range = match std::fs::read_to_string(&path) {
                    None => vec![show_error(&format!(
                    self.docs.remove(uri);
                    Severity::Error => 1,
                    Severity::Information => 3,
                    Severity::Warning => 2,
                    Some(id) => vec![error_response(
                    Some(json!({"uri": path_to_uri(&path), "range": range}))
                    uri,
                    vec![publish_diagnostics(uri, Vec::new())]
                    || (d.analysis.as_mut()).is_some_and(|a| !a.changed_files().is_empty()));
                    })
                    };
                "an internal check of the tool failed while this file was analyzed, and the analysis went on: some of its answers may be missing. That is a bug in the tool, not a mistake in your source. Please report it, with the file, to the tool's owners. In `{}` of module `{}`, during `{}`: {}",
                "code": d.kind,
                "definitionProvider": true,
                "documentFormattingProvider": true,
                "hoverProvider": true,
                "initialize was already received".to_owned(),
                "message": d.message,
                "not initialized",
                "positionEncoding": "utf-16",
                "range": idx.range_json(d.span.start as usize, d.span.end as usize),
                "semanticTokensProvider": {
                "severity": match d.severity {
                "source": "antt",
                "textDocumentSync": {"openClose": true, "change": 1, "save": true},
                && (!d.edited
                (cur_off, cur_col, cur_line) = (line_start, 0, line);
                )),
                ));
                ),
                .chars()
                .map(|c| c.len_utf16() as u32)
                .sum::<u32>();
                // (there is no file for an editor to open)
                // `save` is what makes an editor send didSave at all
                // with includeText the editor sends the saved text; otherwise re-run on ours
                16,
                analysis,
                asked: None,
                c.declaration, c.module, c.during, c.what
                continue;
                continue;
                d.edited = false;
                data.extend([dl, dc, c1 - c0, t.kind.index(), 0]);
                DefSite::BuiltIn { .. } | DefSite::Built { .. } => None,
                DefSite::OtherFile { path, span } => {
                DefSite::ThisFile(span) => Some(
                diagnostics_json(uri, &text, a.as_ref(), &[]),
                diags.push(entry(*at, "ImportChanged", message));
                diags.push(entry(top, "ProjectChanged", project_changed_message(f)));
                doc.said_changed = paths;
                edited: cause == Cause::Changed,
                id,
                if e <= s || !text.is_char_boundary(s) || !text.is_char_boundary(e) {
                import: Some(at), ..
                INVALID_REQUEST,
                j["relatedInformation"] = (d.related.iter())
                json!([{"range": idx.range_json(0, doc.text.len()), "newText": out}])
                l1 -= 1;
                let (ls, le) = idx.line_span(line as usize);
                let c0 = col_at(line, ls, s);
                let c1 = col_at(line, ls, e);
                let dc = if dl == 0 { c0 - prev_col } else { c0 };
                let dl = line - prev_line;
                let doc = &params["textDocument"];
                let e = (t.span.end as usize).min(le);
                let err = error_response(Value::Null, -32700, &format!("parse error: {e}"));
                let idx = LineIndex::new(&doc.text);
                let message = import_changed_message(&describe(f), 0);
                let s = (t.span.start as usize).max(ls);
                let text = params["contentChanges"]
                let text = params["text"]
                let uri = params["textDocument"]["uri"].as_str();
                let uri = params["textDocument"]["uri"].as_str();
                let what = p
                log(format_args!("antt lsp: internal error (panic): {what}"));
                match (doc["uri"].as_str(), doc["text"].as_str()) {
                match (uri, text) {
                match (uri, text) {
                match id {
                None => log(format_args!(
                None => Vec::new(),
                Ok(self.capabilities())
                Ok(Value::Null)
                out.push(publish_diagnostics(
                prev_col = c0;
                prev_line = line;
                return Vec::new();
                said_changed: Vec::new(),
                self.initialized = true;
                self.shutdown = true;
                SERVER_NOT_INITIALIZED,
                Some(f) => log(format_args!("antt lsp: {path}: {} front end", f.name())),
                Some(uri) => {
                std::str::from_utf8(&bytes[i + 1..i + 3]).unwrap_or("zz"),
                text,
                uri,
                write_message(output, &err)?;
                }
                }
                }
                }
                }
                }
                }
                }
                },
            "" => format!("the project file (now {path}), or one that it mounts,"),
            "antt lsp: {path}: the {name} front end panicked: {what}"
            "capabilities": {
            "Caught",
            "code": code,
            "contents": {"kind": "markdown", "value": md},
            "initialize" => {
            "initialize" if self.initialized => Err((
            "internal error while analyzing this file ({name} front end): {what}"
            "message": message,
            "range": idx.range_json(h.span.start as usize, h.span.end as usize),
            "range": idx.range_json(span.start as usize, span.end as usize),
            "serverInfo": {"name": "antt", "version": env!("CARGO_PKG_VERSION")}
            "severity": 3,
            "shutdown" => {
            "source": "antt",
            "textDocument/definition" => self.definition(&params),
            "textDocument/didChange" => {
            "textDocument/didClose" => match params["textDocument"]["uri"].as_str() {
            "textDocument/didOpen" => {
            "textDocument/didSave" => {
            "textDocument/formatting" => self.formatting(&params),
            "textDocument/hover" => self.hover(&params),
            "textDocument/semanticTokens/full" => self.semantic_tokens(&params),
            && (self.looked).is_some_and(|at| now.duration_since(at) < self.look_every)
            && d.text == text
            && i + 2 < bytes.len()
            && let Ok(h) = u8::from_str_radix(
            (None, _) => Vec::new(),
            (Some(l), Some(c)) => Ok(LineIndex::new(&doc.text).offset(l as u32, c as u32) as u32),
            (Some(m), None) => self.notification(&m, params),
            (Some(m), Some(id)) => self.request(&m, id, params),
            )
            )),
            ),
            )],
            )];
            .as_str()
            .as_str()
            .as_str()
            .as_str()
            .collect();
            .docs
            .docs
            .expect("checked by doc()");
            .filter_map(|site| match site {
            .get(uri)
            .get(uri)
            .map_err(|why| (REQUEST_FAILED, format!("not formatted: {why}")))?;
            .ok_or((INVALID_PARAMS, "missing textDocument.uri".to_owned()))?;
            .ok_or((INVALID_PARAMS, "missing textDocument.uri".to_owned()))?;
            .ok_or((INVALID_PARAMS, "missing textDocument.uri".to_owned()))?;
            .ok_or((INVALID_REQUEST, format!("{uri} is not open")))?;
            .ok_or((INVALID_REQUEST, format!("{uri} is not open")))?;
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or("(no message)");
            // a document nobody analyzes has no tokens rather than an error
            // a response to something we sent (we send no requests) or junk: ignore
            // back, is reported again
            // compared in the message's own words, so a changed file that is then deleted, or comes
            // file not analyzed" has an answer
            // full-document sync: the last change carries the whole text
            // initialized, $/cancelRequest, $/setTrace, workspace/didChangeConfiguration, …
            // LSP's DiagnosticRelatedInformation: places in this same document
            // not reach into that line
            // one line per document on stderr (the editor's output pane), so that "why is this
            // rather than encoded into a negative delta
            // the front end promises disjoint tokens; one that breaks the promise is dropped
            // the last line the token has text on: a token ending exactly at a line start does
            _ => Err((INVALID_PARAMS, "missing position".to_owned())),
            _ => Err((METHOD_NOT_FOUND, format!("no such method: {method}"))),
            _ => Vec::new(),
            continue;
            cur_col
            cur_col += text[cur_off..off]
            cur_off = off;
            debug_assert!(t.span.start >= prev_end, "overlapping token {t:?}");
            doc.asked = f.map(|f| analyzed(*f, (&path, &doc.text), (at, true), last));
            doc.asked.take_if(|it| !it.changed_files().is_empty());
            docs: HashMap::new(),
            Document {
            Err((code, msg)) => error_response(id, code, &msg),
            Err((INVALID_REQUEST, _)) => return Ok(json!({"data": []})),
            Err(e) => return Err(e),
            Err(e) => {
            Err(p) => {
            for line in l0..=l1 {
            format!(
            front_ends,
            gone => format!("the project file ({path}{gone})"),
            i += 3;
            if !d.related.is_empty() {
            if !reload {
            if cause == Cause::Saved {
            if l1 > l0 && idx.line_span(l1 as usize).0 == t.span.end as usize {
            if line != cur_line || off < cur_off {
            if paths != doc.said_changed {
            if t.span.is_empty() || t.span.start < prev_end {
            initialized: false,
            j
            kind: "Internal".to_owned(),
            let changed = a.changed_files();
            let f = (self.front_ends.iter()).find(|f| f.handles(&path, &doc.text));
            let l0 = idx.line_of(t.span.start as usize) as u32;
            let last = doc.analysis.as_deref();
            let mut j = json!({
            let mut l1 = idx.line_of(t.span.end as usize) as u32;
            let path = uri_to_path(uri);
            let paths: Vec<String> = changed.iter().map(describe).collect();
            let reload = cause == Cause::Saved
            let Some(a) = &mut doc.analysis else { continue };
            look_every: std::time::Duration::from_secs(1),
            looked: None,
            match front_end {
            md += &format!("\n\nat this use:\n```antt\n{inst}\n```");
            md += &format!("\n\ncontext:\n```antt\n{cx}\n```");
            md += &format!("\n\n{doc}");
            message: self.0.clone(),
            named.push(format!("{} more", through.len() - named.len()));
            None => Err((INVALID_REQUEST, format!("no antt front end reads {uri}"))),
            None => Err((INVALID_REQUEST, format!("{uri} is not open"))),
            None => Value::Null,
            None => Vec::new(),
            Ok(outs) => outs,
            Ok(v) => json!({"jsonrpc": "2.0", "id": id, "result": v}),
            Ok(v) => v,
            Ok(x) => x,
            out.extend(self.stale_imports(saved));
            out.push(h);
            prev_end = t.span.end;
            ReadFile::Module {
            ReadFile::Module { import: None, .. } => through.push(f),
            ReadFile::Project { .. } => {
            related: Vec::new(),
            return Ok(None);
            return Ok(server.shutdown);
            return Ok(Value::Null);
            return Ok(Value::Null);
            return Ok(Value::Null);
            return Ok(Value::Null);
            return Ok(Value::Null);
            return vec![error_response(
            return vec![error_response(id, INVALID_REQUEST, "shut down")];
            return Vec::new();
            return Vec::new();
            s += &format!("%{b:02X}");
            s.push(b as char);
            server.handle(msg)
            severity: Severity::Error,
            shutdown: false,
            Some(a) => Ok((doc, a.as_ref())),
            Some(a) => vec![publish_diagnostics(
            Some(doc) => Ok(doc.analysis.as_ref().map(|a| (doc, a.as_ref()))),
            Some(out) => {
            Some(out) if out == doc.text => json!([]),
            span: antt_ide::Span { start: 0, end: 0 },
            top,
            uri.to_owned(),
            write_message(output, &out)?;
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => {
            })
            });
            },
            },
            },
        "jsonrpc": "2.0",
        "jsonrpc": "2.0",
        "method": "textDocument/publishDiagnostics",
        "method": "window/showMessage",
        "params": {"type": 1, "message": message}
        "params": {"uri": uri, "diagnostics": diagnostics}
        "{what} changed on disk since this document was analyzed"
        "{what}, so the errors, hovers and definitions shown here may be out of date: save the document, even unchanged, to analyze it again"
        "{} has changed since this document was analyzed",
        &mut self,
        ))) as Box<dyn Analysis>
        ));
        );
        );
        .collect();
        .diagnostics()
        .into_iter()
        .lock()
        .map(|d| {
        .write_all(format!("{line}\n").as_bytes());
        // ("now": it need not be the file that the analysis read)
        // (a set's name is replaced by its list before a tactic runs, as a macro is expanded)
        // (taken after the check, which reads every file: one that takes longer than the interval is still followed by a pause)
        // a cursor so that columns are counted incrementally along a line, not from its start
        // a save has just written a file, so the check below does not wait out its interval
        // answer, so the editor is asked to show the words
        // check (`stale_imports`)
        // elaborator picks one); null when there is none
        // for every token (a printed core file has very long lines)
        // Location[]: one per candidate site (an overloaded constructor has several until the
        // message, not the editor session: a request gets InternalError; a notification has nothing to
        // no changed files to report yet: one written while the analysis ran is found by a later
        // no file is watched, so every message is a chance to check the files the documents read
        // one message's failure — a panic anywhere below, the checker included — costs that
        // the protocol: notifications before `initialize` are dropped
        // the same text as last analyzed: nothing to do, unless this is a save that reloads (of an
        // unedited document, or of one that read a file which has changed on disk since)
        0 => format!("module {which} has"),
        1 => format!("module {which}, which this document depends on, has"),
        _ => format!("modules that this document depends on, {which}, have"),
        Box::new(Failed(format!(
        caught["severity"] = 2.into();
        describe(f)
        diags.push(caught);
        diags.push(entry(top, "ImportChanged", message));
        false => ", no longer on disk",
        false => f.analyze_near(path, text, near.0, near.1),
        for (uri, doc) in &mut self.docs {
        for out in outs {
        for t in tokens {
        i += 1;
        if !self.docs.contains_key(uri) {
        if !self.initialized && method != "initialize" {
        if !self.initialized {
        if !whatever_the_interval
        if b.is_ascii_alphanumeric() || b"/-._~".contains(&b) {
        if bytes[i] == b'%'
        if far && !doc.asked.as_ref().is_some_and(|it| it.answers_at(at)) {
        if let Some(cx) = &h.context {
        if let Some(d) = self.docs.get_mut(uri)
        if let Some(doc) = &h.doc {
        if let Some(inst) = &instantiated {
        if locations.is_empty() {
        if msg.get("method").and_then(Value::as_str) == Some("exit") {
        if self.initialized && !self.shutdown {
        if self.shutdown {
        if through.len() > named.len() {
        json!({
        json!({
        let (declared, instantiated) = h.shown();
        let (doc, analysis) = match self.doc(params) {
        let (mut cur_off, mut cur_col, mut cur_line) = (0usize, 0u32, 0u32);
        let (mut prev_line, mut prev_col) = (0u32, 0u32);
        let analysis = front_end.map(|f| analyzed(*f, (&path, &text), near, last));
        let analysis = if far { &doc.asked } else { &doc.analysis };
        let at = Self::offset(doc, params)?;
        let before = self.docs.get(uri).map_or("", |it| &it.text);
        let doc = self
        let doc = self
        let doc = self.docs.get_mut(uri).expect("it is open");
        let edited = before.bytes().zip(text.bytes()).take_while(|(a, b)| a == b);
        let far = !analysis.answers_at(at);
        let formatted = (front_end.format(&path, &doc.text))
        let front_end = self.front_ends.iter().find(|f| f.handles(&path, &text));
        let id = msg.get("id").cloned();
        let id = msg.get("id").cloned();
        let idx = LineIndex::new(&doc.text);
        let idx = LineIndex::new(&doc.text);
        let idx = LineIndex::new(&doc.text);
        let last = self.docs.get(uri).and_then(|it| it.analysis.as_deref());
        let legend: Vec<&str> = TokenKind::ALL.iter().map(|k| token_type_name(*k)).collect();
        let locations: Vec<Value> = (analysis.definition(offset).into_iter())
        let message = import_changed_message(&named.join(", "), through.len());
        let method = msg.get("method").and_then(Value::as_str).map(str::to_owned);
        let msg: Value = match serde_json::from_slice(&body) {
        let mut caught = entry(
        let mut col_at = |line: u32, line_start: usize, off: usize| -> u32 {
        let mut data: Vec<u32> = Vec::new();
        let mut md = format!("```antt\n{declared}\n```");
        let mut named: Vec<String> = through.iter().take(3).map(|f| describe(f)).collect();
        let mut out = match (method, id) {
        let mut out = Vec::new();
        let mut prev_end = 0u32;
        let mut tokens = analysis.tokens();
        let name = f.name();
        let near = (edited.count() as u32, false);
        let now = std::time::Instant::now();
        let out = match &analysis {
        let outs = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let p = &params["position"];
        let params = msg.get("params").cloned().unwrap_or(Value::Null);
        let path = uri_to_path(uri);
        let path = uri_to_path(uri);
        let result = match method {
        let saved = method.as_deref() == Some("textDocument/didSave");
        let Some((doc, analysis)) = self.doc_or_none(params)? else {
        let Some((doc, analysis, offset)) = self.doc_at(params)? else {
        let Some((doc, analysis, offset)) = self.doc_at(params)? else {
        let Some(front_end) = self.front_ends.iter().find(|f| f.handles(&path, &doc.text)) else {
        let Some(h) = analysis.hover(offset) else {
        let text = doc.text.as_str();
        let uri = params["textDocument"]["uri"]
        let uri = params["textDocument"]["uri"]
        let uri = params["textDocument"]["uri"]
        let uri = params["textDocument"]["uri"]
        let uri = params["textDocument"]["uri"].as_str().expect("it is open");
        let what = (payload.downcast_ref::<String>().map(String::as_str))
        log(format_args!(
        match &doc.analysis {
        match (p["line"].as_u64(), p["character"].as_u64()) {
        match f {
        match method {
        match self.docs.get(uri) {
        None
        Ok(analysis.as_deref().map(|it| (&*doc, it, at)))
        Ok(json!({
        Ok(json!({"data": data}))
        Ok(match formatted {
        Ok(Value::Array(locations))
        out
        out
        out
        out.push(bytes[i]);
        params: &Value,
        ReadFile::Module { name, path, .. } => format!("`{name}` ({path}{})", gone(path)),
        ReadFile::Project { path: None } => "the project file".to_owned(),
        ReadFile::Project { path: Some(path) } => match gone(path) {
        return uri.to_owned();
        self
        self.docs.insert(
        self.look_every = d;
        self.looked = Some(std::time::Instant::now());
        Server {
        TokenKind::Binder => "parameter",
        TokenKind::Cofibration => "cofibration",
        TokenKind::Comment => "comment",
        TokenKind::Constructor => "enumMember",
        TokenKind::DataType => "type",
        TokenKind::Definition => "function",
        TokenKind::Dimension => "interval",
        TokenKind::Field => "property",
        TokenKind::Hole => "hole",
        TokenKind::Keyword => "keyword",
        TokenKind::Level => "typeParameter",
        TokenKind::Module => "namespace",
        TokenKind::Number => "number",
        TokenKind::OperatorPart => "operator",
        TokenKind::Projection => "property",
        TokenKind::Record => "struct",
        TokenKind::Ruleset => "macro",
        TokenKind::String => "string",
        TokenKind::Variable => "variable",
        tokens.sort_by_key(|t| t.span.start);
        true => "",
        true => f.analyze(path, text),
        vec![antt_ide::Diagnostic {
        vec![match result {
        Vec::new()
        Vec::new()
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
        } else {
        })
        })
        })
        })
        }))
        })) {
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
        }]
        }]
    (path, text): (&str, &str),
    )
    ) -> Result<Option<(&Document, &dyn Analysis, u32)>, RpcError> {
    ))
    ))
    // the modules with no import here: one entry for them all, at
    // the top of the document, naming the first few
    /// `textDocument/formatting`: the front end's canonical form of the whole document as one edit
    /// alone; the parse error is already a diagnostic). Any other refusal is an error that says why.
    /// Analyses nothing, and sends nothing for a document whose changed files are the ones last
    /// analyzed.
    /// As [`Server::doc_or_none`], with the request's place and an analysis that has the answers there.
    /// As [`Server::doc`], but a document that is open and merely not analyzed (no front end reads
    /// bits), lengths in UTF-16 units. A token spanning lines (a block comment) is split per
    /// default).
    /// document's text was analyzed when the edit arrived, so its save analyzes it again only if a
    /// each as the message named it ([`describe`]).
    /// file it read has changed since; the save of an unedited one always asks for a reload.
    /// found. A file no front end handles is stored (so later requests do not fail) but not
    /// front end has no formatter or the text does not parse (the editor then leaves the buffer
    /// it) is `None` — "no answer" — rather than a failed request the editor would report.
    /// line, since clients need not support multi-line tokens.
    /// message at every keystroke, and a document can read hundreds of files.
    /// neither).
    /// One incoming message; the messages to send in reply (a response, notifications, both or
    /// Publishes again the diagnostics of each open document for which a file has changed on disk
    /// replacing all of it — or no edits when the text is already canonical, and `null` when the
    /// reported. Does nothing within `look_every` of the last check, unless `whatever_the_interval`.
    /// Sets the least time between two checks of the files the open documents read (one second by
    /// since it was analyzed, with the entries that [`diagnostics_json`] adds for such files.
    /// start delta — from the previous token on the same line — length, type index, modifier
    /// Store the text, analyze it with the front end that handles this path, publish what it
    /// The analysis that was made for the last hover or jump which `analysis` could not answer.
    /// The files the analysis read that the last published diagnostics said had changed on disk,
    /// The least time between two such checks ([`Server::stale_imports`]): an editor sends a
    /// The request's options are ignored: the canonical form has none (`docs/tooling.md`, "The formatter").
    /// The tokens, in the protocol's relative encoding: five integers per token (line delta,
    /// When the files the open documents' analyses read were last checked for changes on disk.
    /// Whether the text has changed since the document was opened or last saved. An edited
    analysis: &dyn Analysis,
    analysis: Option<Box<dyn Analysis>>,
    asked: Option<Box<dyn Analysis>>,
    Changed,
    changed: &[ReadFile],
    diags
    docs: HashMap<String, Document>,
    edited: bool,
    f: &dyn FrontEnd,
    fn capabilities(&self) -> Value {
    fn definition(&mut self, params: &Value) -> Result<Value, RpcError> {
    fn definition(&self, _offset: u32) -> Vec<antt_ide::DefSite> {
    fn diagnostics(&self) -> Vec<antt_ide::Diagnostic> {
    fn doc(&self, params: &Value) -> Result<(&Document, &dyn Analysis), RpcError> {
    fn doc_at(
    fn doc_or_none(&self, params: &Value) -> Result<Option<(&Document, &dyn Analysis)>, RpcError> {
    fn formatting(&self, params: &Value) -> Result<Value, RpcError> {
    fn hover(&mut self, params: &Value) -> Result<Value, RpcError> {
    fn hover(&self, _offset: u32) -> Option<antt_ide::Hover> {
    fn notification(&mut self, method: &str, params: Value) -> Vec<Value> {
    fn offset(doc: &Document, params: &Value) -> Result<u32, RpcError> {
    fn request(&mut self, method: &str, id: Value, params: Value) -> Vec<Value> {
    fn semantic_tokens(&self, params: &Value) -> Result<Value, RpcError> {
    fn stale_imports(&mut self, whatever_the_interval: bool) -> Vec<Value> {
    fn tokens(&self) -> Vec<antt_ide::Token> {
    fn update(&mut self, uri: &str, text: String, cause: Cause) -> Vec<Value> {
    for b in path.bytes() {
    for c in analysis.caught() {
    for f in changed {
    format!(
    front_ends: &'f [&'f dyn FrontEnd],
    front_ends: &[&dyn FrontEnd],
    if !through.is_empty() {
    initialized: bool,
    input: &mut impl BufRead,
    json!({
    json!({
    json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
    last: Option<&dyn Analysis>,
    let _ = std::io::stderr()
    let analyze = || match last.is_some_and(|it| it.is_long_again(near.1)) {
    let bytes = rest.as_bytes();
    let entry = |span: antt_ide::Span, code: &str, message: String| {
    let failed = |payload: Box<dyn std::any::Any + Send>| {
    let gone = |path: &str| match std::path::Path::new(path).exists() {
    let idx = LineIndex::new(text);
    let mut diags: Vec<Value> = analysis
    let mut i = 0;
    let mut out: Vec<u8> = Vec::with_capacity(bytes.len());
    let mut s = String::from("file://");
    let mut server = Server::new(front_ends);
    let mut through: Vec<&ReadFile> = Vec::new();
    let Some(rest) = uri.strip_prefix("file://") else {
    let top = antt_ide::Span::visible(text, 0, 0);
    let what = match through {
    look_every: std::time::Duration,
    looked: Option<std::time::Instant>,
    match f {
    match k {
    near: (u32, bool),
    Ok(server.shutdown)
    Opened,
    out_of_date(&format!(
    out_of_date(&format!(
    output: &mut impl Write,
    pub fn handle(&mut self, msg: Value) -> Vec<Value> {
    pub fn looking_every(mut self, d: std::time::Duration) -> Server<'f> {
    pub fn new(front_ends: &'f [&'f dyn FrontEnd]) -> Server<'f> {
    s
    said_changed: Vec<String>,
    Saved,
    shutdown: bool,
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(analyze)).unwrap_or_else(failed)
    String::from_utf8(out).unwrap_or_else(|_| rest.to_owned())
    text: &str,
    text: String,
    uri: &str,
    while i < bytes.len() {
    while let Some(body) = read_message(input)? {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy, PartialEq, Eq)]
) -> Box<dyn Analysis> {
) -> io::Result<bool> {
) -> Vec<Value> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The request loop and the open-document store.
/// (0 for the one module at an import).
/// [`FrontEnd::analyze_near`], unless the `last` analysis was long. A panic (a bug in a front end) must not end the session or leave the document unregistered: it becomes the document's one diagnostic.
/// `changed` ([`Analysis::changed_files`]). `ImportChanged`: one at each import, and one shared entry for the
/// `clippy::print_stderr` denies it outside tests. A failure here is dropped: the log is an aside.
/// `eprintln!` panics if that write fails, which would end the session, so
/// `file:///a/b%20c.antt` → `/a/b c.antt`; anything else is returned unchanged (the front end
/// `what` has happened; what follows from it for the document, and what to do.
/// A changed file as a message names it: its module or that it is the project file, its path, and
/// A request's failure: the JSON-RPC error code and message.
/// and went on from ([`Analysis::caught`]), at the top of the document, since it has no place of its own; then the entries for
/// Asks the editor to show `message` as an error: for what has no request to answer and no document to mark.
/// JSON-RPC error codes the server uses.
/// modules with no import there. `ProjectChanged`: the project file.
/// One open document: the editor's text and what the front end made of it.
/// only looks at the extension).
/// process exit code the protocol prescribes follows from it.
/// Serve until `exit` (or end of input). `Ok(true)` if `shutdown` preceded `exit` — the
/// standard supertype — where none does.
/// The analysis of a document whose front end panicked: one diagnostic, nothing else.
/// The diagnostics of `analysis` as the protocol wants them; then an entry `Caught` for each panic that the front end caught
/// The LSP semantic-token type each kind is shown as: standard types where one fits (so every
/// them ([`describe`]); `through`: how many they are when the document does not import them itself
/// theme colors them), antt-specific ones — declared in the extension's package.json with a
/// What a document is told about files it read that no longer hold what was read: `which` names
/// What a document is told about its project file `f`, which has changed.
/// whether it is still there.
/// Why a document's text arrives ([`Server::update`]).
/// Writes `line` and a newline on standard error (the editor's output pane) in one write.
const INTERNAL_ERROR: i64 = -32603;
const INVALID_PARAMS: i64 = -32602;
const INVALID_REQUEST: i64 = -32600;
const METHOD_NOT_FOUND: i64 = -32601;
const REQUEST_FAILED: i64 = -32803;
const SERVER_NOT_INITIALIZED: i64 = -32002;
enum Cause {
fn analyzed(
fn describe(f: &ReadFile) -> String {
fn diagnostics_json(
fn error_response(id: Value, code: i64, message: &str) -> Value {
fn import_changed_message(which: &str, through: usize) -> String {
fn log(line: std::fmt::Arguments<'_>) {
fn out_of_date(what: &str) -> String {
fn project_changed_message(f: &ReadFile) -> String {
fn publish_diagnostics(uri: &str, diagnostics: Vec<Value>) -> Value {
fn show_error(message: &str) -> Value {
impl Analysis for Failed {
impl<'f> Server<'f> {
pub fn path_to_uri(path: &str) -> String {
pub fn run(
pub fn token_type_name(k: TokenKind) -> &'static str {
pub fn uri_to_path(uri: &str) -> String {
pub struct Server<'f> {
struct Document {
struct Failed(String);
type RpcError = (i64, String);
use antt_ide::{Analysis, DefSite, FrontEnd, ReadFile, Severity, TokenKind};
use crate::framing::{read_message, write_message};
use crate::position::LineIndex;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io::{self, BufRead, Write};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
