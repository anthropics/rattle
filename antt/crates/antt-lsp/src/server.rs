// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The request loop and the open-document store.

use crate::framing::{read_message, write_message};
use crate::position::LineIndex;
use antt_ide::{Analysis, DefSite, FrontEnd, ReadFile, Severity, TokenKind};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::io::{self, BufRead, Write};

/// JSON-RPC error codes the server uses.
const METHOD_NOT_FOUND: i64 = -32601;
const INVALID_REQUEST: i64 = -32600;
const INVALID_PARAMS: i64 = -32602;
const SERVER_NOT_INITIALIZED: i64 = -32002;
const INTERNAL_ERROR: i64 = -32603;
const REQUEST_FAILED: i64 = -32803;

/// A request's failure: the JSON-RPC error code and message.
type RpcError = (i64, String);

/// Why a document's text arrives ([`Server::update`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Cause {
    Opened,
    Changed,
    Saved,
}

/// One open document: the editor's text and what the front end made of it.
struct Document {
    text: String,
    analysis: Option<Box<dyn Analysis>>,
    /// The analysis that was made for the last hover or jump which `analysis` could not answer.
    asked: Option<Box<dyn Analysis>>,
    /// The files the analysis read that the last published diagnostics said had changed on disk,
    /// each as the message named it ([`describe`]).
    said_changed: Vec<String>,
    /// Whether the text has changed since the document was opened or last saved. An edited
    /// document's text was analyzed when the edit arrived, so its save analyzes it again only if a
    /// file it read has changed since; the save of an unedited one always asks for a reload.
    edited: bool,
}

pub struct Server<'f> {
    front_ends: &'f [&'f dyn FrontEnd],
    docs: HashMap<String, Document>,
    initialized: bool,
    shutdown: bool,
    /// When the files the open documents' analyses read were last checked for changes on disk.
    looked: Option<std::time::Instant>,
    /// The least time between two such checks ([`Server::stale_imports`]): an editor sends a
    /// message at every keystroke, and a document can read hundreds of files.
    look_every: std::time::Duration,
}

/// Writes `line` and a newline on standard error (the editor's output pane) in one write.
/// `eprintln!` panics if that write fails, which would end the session, so
/// `clippy::print_stderr` denies it outside tests. A failure here is dropped: the log is an aside.
fn log(line: std::fmt::Arguments<'_>) {
    let _ = std::io::stderr()
        .lock()
        .write_all(format!("{line}\n").as_bytes());
}

/// [`FrontEnd::analyze_near`], unless the `last` analysis was long. A panic (a bug in a front end) must not end the session or leave the document unregistered: it becomes the document's one diagnostic.
fn analyzed(
    f: &dyn FrontEnd,
    (path, text): (&str, &str),
    near: (u32, bool),
    last: Option<&dyn Analysis>,
) -> Box<dyn Analysis> {
    let analyze = || match last.is_some_and(|it| it.is_long_again(near.1)) {
        true => f.analyze(path, text),
        false => f.analyze_near(path, text, near.0, near.1),
    };
    let failed = |payload: Box<dyn std::any::Any + Send>| {
        let what = (payload.downcast_ref::<String>().map(String::as_str))
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or("(no message)");
        let name = f.name();
        log(format_args!(
            "antt lsp: {path}: the {name} front end panicked: {what}"
        ));
        Box::new(Failed(format!(
            "internal error while analyzing this file ({name} front end): {what}"
        ))) as Box<dyn Analysis>
    };
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(analyze)).unwrap_or_else(failed)
}

/// Serve until `exit` (or end of input). `Ok(true)` if `shutdown` preceded `exit` — the
/// process exit code the protocol prescribes follows from it.
pub fn run(
    input: &mut impl BufRead,
    output: &mut impl Write,
    front_ends: &[&dyn FrontEnd],
) -> io::Result<bool> {
    let mut server = Server::new(front_ends);
    while let Some(body) = read_message(input)? {
        let msg: Value = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                let err = error_response(Value::Null, -32700, &format!("parse error: {e}"));
                write_message(output, &err)?;
                continue;
            }
        };
        if msg.get("method").and_then(Value::as_str) == Some("exit") {
            return Ok(server.shutdown);
        }
        // one message's failure — a panic anywhere below, the checker included — costs that
        // message, not the editor session: a request gets InternalError; a notification has nothing to
        // answer, so the editor is asked to show the words
        let id = msg.get("id").cloned();
        let outs = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            server.handle(msg)
        })) {
            Ok(outs) => outs,
            Err(p) => {
                let what = p
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| p.downcast_ref::<&str>().copied())
                    .unwrap_or("(no message)");
                log(format_args!("antt lsp: internal error (panic): {what}"));
                match id {
                    Some(id) => vec![error_response(
                        id,
                        INTERNAL_ERROR,
                        &format!("internal error: {what}"),
                    )],
                    None => vec![show_error(&format!(
                        "antt lsp: internal error: {what}. That is a bug in the tool, not a mistake in your source. What the editor shows of the file may be out of date until its next change"
                    ))],
                }
            }
        };
        for out in outs {
            write_message(output, &out)?;
        }
    }
    Ok(server.shutdown)
}

impl<'f> Server<'f> {
    pub fn new(front_ends: &'f [&'f dyn FrontEnd]) -> Server<'f> {
        Server {
            front_ends,
            docs: HashMap::new(),
            initialized: false,
            shutdown: false,
            looked: None,
            look_every: std::time::Duration::from_secs(1),
        }
    }

    /// Sets the least time between two checks of the files the open documents read (one second by
    /// default).
    pub fn looking_every(mut self, d: std::time::Duration) -> Server<'f> {
        self.look_every = d;
        self
    }

    /// One incoming message; the messages to send in reply (a response, notifications, both or
    /// neither).
    pub fn handle(&mut self, msg: Value) -> Vec<Value> {
        let method = msg.get("method").and_then(Value::as_str).map(str::to_owned);
        // a save has just written a file, so the check below does not wait out its interval
        let saved = method.as_deref() == Some("textDocument/didSave");
        let id = msg.get("id").cloned();
        let params = msg.get("params").cloned().unwrap_or(Value::Null);
        let mut out = match (method, id) {
            (Some(m), Some(id)) => self.request(&m, id, params),
            (Some(m), None) => self.notification(&m, params),
            // a response to something we sent (we send no requests) or junk: ignore
            (None, _) => Vec::new(),
        };
        // no file is watched, so every message is a chance to check the files the documents read
        if self.initialized && !self.shutdown {
            out.extend(self.stale_imports(saved));
        }
        out
    }

    fn request(&mut self, method: &str, id: Value, params: Value) -> Vec<Value> {
        if !self.initialized && method != "initialize" {
            return vec![error_response(
                id,
                SERVER_NOT_INITIALIZED,
                "not initialized",
            )];
        }
        if self.shutdown {
            return vec![error_response(id, INVALID_REQUEST, "shut down")];
        }
        let result = match method {
            "initialize" if self.initialized => Err((
                INVALID_REQUEST,
                "initialize was already received".to_owned(),
            )),
            "initialize" => {
                self.initialized = true;
                Ok(self.capabilities())
            }
            "shutdown" => {
                self.shutdown = true;
                Ok(Value::Null)
            }
            "textDocument/semanticTokens/full" => self.semantic_tokens(&params),
            "textDocument/hover" => self.hover(&params),
            "textDocument/definition" => self.definition(&params),
            "textDocument/formatting" => self.formatting(&params),
            _ => Err((METHOD_NOT_FOUND, format!("no such method: {method}"))),
        };
        vec![match result {
            Ok(v) => json!({"jsonrpc": "2.0", "id": id, "result": v}),
            Err((code, msg)) => error_response(id, code, &msg),
        }]
    }

    fn notification(&mut self, method: &str, params: Value) -> Vec<Value> {
        // the protocol: notifications before `initialize` are dropped
        if !self.initialized {
            return Vec::new();
        }
        match method {
            "textDocument/didOpen" => {
                let doc = &params["textDocument"];
                match (doc["uri"].as_str(), doc["text"].as_str()) {
                    (Some(uri), Some(text)) => self.update(uri, text.to_owned(), Cause::Opened),
                    _ => Vec::new(),
                }
            }
            // full-document sync: the last change carries the whole text
            "textDocument/didChange" => {
                let uri = params["textDocument"]["uri"].as_str();
                let text = params["contentChanges"]
                    .as_array()
                    .and_then(|cs| cs.last())
                    .and_then(|c| c["text"].as_str());
                match (uri, text) {
                    (Some(uri), Some(text)) => self.update(uri, text.to_owned(), Cause::Changed),
                    _ => Vec::new(),
                }
            }
            "textDocument/didSave" => {
                let uri = params["textDocument"]["uri"].as_str();
                // with includeText the editor sends the saved text; otherwise re-run on ours
                let text = params["text"]
                    .as_str()
                    .map(str::to_owned)
                    .or_else(|| uri.and_then(|u| self.docs.get(u)).map(|d| d.text.clone()));
                match (uri, text) {
                    (Some(uri), Some(text)) => self.update(uri, text, Cause::Saved),
                    _ => Vec::new(),
                }
            }
            "textDocument/didClose" => match params["textDocument"]["uri"].as_str() {
                Some(uri) => {
                    self.docs.remove(uri);
                    vec![publish_diagnostics(uri, Vec::new())]
                }
                None => Vec::new(),
            },
            // initialized, $/cancelRequest, $/setTrace, workspace/didChangeConfiguration, …
            _ => Vec::new(),
        }
    }

    fn capabilities(&self) -> Value {
        let legend: Vec<&str> = TokenKind::ALL.iter().map(|k| token_type_name(*k)).collect();
        json!({
            "capabilities": {
                "positionEncoding": "utf-16",
                // `save` is what makes an editor send didSave at all
                "textDocumentSync": {"openClose": true, "change": 1, "save": true},
                "hoverProvider": true,
                "definitionProvider": true,
                "documentFormattingProvider": true,
                "semanticTokensProvider": {
                    "legend": {"tokenTypes": legend, "tokenModifiers": []},
                    "full": true
                }
            },
            "serverInfo": {"name": "antt", "version": env!("CARGO_PKG_VERSION")}
        })
    }

    /// Store the text, analyze it with the front end that handles this path, publish what it
    /// found. A file no front end handles is stored (so later requests do not fail) but not
    /// analyzed.
    fn update(&mut self, uri: &str, text: String, cause: Cause) -> Vec<Value> {
        // the same text as last analyzed: nothing to do, unless this is a save that reloads (of an
        // unedited document, or of one that read a file which has changed on disk since)
        if let Some(d) = self.docs.get_mut(uri)
            && d.text == text
        {
            let reload = cause == Cause::Saved
                && (!d.edited
                    || (d.analysis.as_mut()).is_some_and(|a| !a.changed_files().is_empty()));
            if cause == Cause::Saved {
                d.edited = false;
            }
            if !reload {
                return Vec::new();
            }
        }
        let path = uri_to_path(uri);
        let front_end = self.front_ends.iter().find(|f| f.handles(&path, &text));
        if !self.docs.contains_key(uri) {
            // one line per document on stderr (the editor's output pane), so that "why is this
            // file not analyzed" has an answer
            match front_end {
                Some(f) => log(format_args!("antt lsp: {path}: {} front end", f.name())),
                None => log(format_args!(
                    "antt lsp: {path}: no front end reads this file"
                )),
            }
        }
        let before = self.docs.get(uri).map_or("", |it| &it.text);
        let edited = before.bytes().zip(text.bytes()).take_while(|(a, b)| a == b);
        let near = (edited.count() as u32, false);
        let last = self.docs.get(uri).and_then(|it| it.analysis.as_deref());
        let analysis = front_end.map(|f| analyzed(*f, (&path, &text), near, last));
        // no changed files to report yet: one written while the analysis ran is found by a later
        // check (`stale_imports`)
        let out = match &analysis {
            Some(a) => vec![publish_diagnostics(
                uri,
                diagnostics_json(uri, &text, a.as_ref(), &[]),
            )],
            None => Vec::new(),
        };
        self.docs.insert(
            uri.to_owned(),
            Document {
                text,
                analysis,
                asked: None,
                said_changed: Vec::new(),
                edited: cause == Cause::Changed,
            },
        );
        out
    }

    /// Publishes again the diagnostics of each open document for which a file has changed on disk
    /// since it was analyzed, with the entries that [`diagnostics_json`] adds for such files.
    /// Analyses nothing, and sends nothing for a document whose changed files are the ones last
    /// reported. Does nothing within `look_every` of the last check, unless `whatever_the_interval`.
    fn stale_imports(&mut self, whatever_the_interval: bool) -> Vec<Value> {
        let now = std::time::Instant::now();
        if !whatever_the_interval
            && (self.looked).is_some_and(|at| now.duration_since(at) < self.look_every)
        {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (uri, doc) in &mut self.docs {
            doc.asked.take_if(|it| !it.changed_files().is_empty());
            let Some(a) = &mut doc.analysis else { continue };
            let changed = a.changed_files();
            // compared in the message's own words, so a changed file that is then deleted, or comes
            // back, is reported again
            let paths: Vec<String> = changed.iter().map(describe).collect();
            if paths != doc.said_changed {
                out.push(publish_diagnostics(
                    uri,
                    diagnostics_json(uri, &doc.text, a.as_ref(), &changed),
                ));
                doc.said_changed = paths;
            }
        }
        // (taken after the check, which reads every file: one that takes longer than the interval is still followed by a pause)
        self.looked = Some(std::time::Instant::now());
        out
    }

    fn doc(&self, params: &Value) -> Result<(&Document, &dyn Analysis), RpcError> {
        let uri = params["textDocument"]["uri"]
            .as_str()
            .ok_or((INVALID_PARAMS, "missing textDocument.uri".to_owned()))?;
        let doc = self
            .docs
            .get(uri)
            .ok_or((INVALID_REQUEST, format!("{uri} is not open")))?;
        match &doc.analysis {
            Some(a) => Ok((doc, a.as_ref())),
            None => Err((INVALID_REQUEST, format!("no antt front end reads {uri}"))),
        }
    }

    /// As [`Server::doc`], but a document that is open and merely not analyzed (no front end reads
    /// it) is `None` — "no answer" — rather than a failed request the editor would report.
    fn doc_or_none(&self, params: &Value) -> Result<Option<(&Document, &dyn Analysis)>, RpcError> {
        let uri = params["textDocument"]["uri"]
            .as_str()
            .ok_or((INVALID_PARAMS, "missing textDocument.uri".to_owned()))?;
        match self.docs.get(uri) {
            None => Err((INVALID_REQUEST, format!("{uri} is not open"))),
            Some(doc) => Ok(doc.analysis.as_ref().map(|a| (doc, a.as_ref()))),
        }
    }

    /// As [`Server::doc_or_none`], with the request's place and an analysis that has the answers there.
    fn doc_at(
        &mut self,
        params: &Value,
    ) -> Result<Option<(&Document, &dyn Analysis, u32)>, RpcError> {
        let Some((doc, analysis)) = self.doc_or_none(params)? else {
            return Ok(None);
        };
        let at = Self::offset(doc, params)?;
        let far = !analysis.answers_at(at);
        let uri = params["textDocument"]["uri"].as_str().expect("it is open");
        let doc = self.docs.get_mut(uri).expect("it is open");
        if far && !doc.asked.as_ref().is_some_and(|it| it.answers_at(at)) {
            let path = uri_to_path(uri);
            let f = (self.front_ends.iter()).find(|f| f.handles(&path, &doc.text));
            let last = doc.analysis.as_deref();
            doc.asked = f.map(|f| analyzed(*f, (&path, &doc.text), (at, true), last));
        }
