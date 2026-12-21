// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scripted editor session against a stub front end: framing, the request loop, position
//! and token encoding, and the protocol shapes the editor relies on.

use crate::{LineIndex, Server, read_message, run, write_message};
use antt_ide::{
    Analysis, DefSite, Diagnostic, FrontEnd, Hover, ReadFile, Severity, Span, Token, TokenKind,
};
use serde_json::{Value, json};

/// Reports what it is told to: one diagnostic on "bad" (and a panic, when asked for them, at "explode"), tokens for every word, hover and
/// definition for the word "use" pointing at the word "def"; the words "far", "odd", "sham" and "twin" are declared in other files ([`FAR`], [`ODD`], [`SHAM`], [`TWIN`]), and
/// "woven" was made from a place in the first; a line `reads PATH` makes PATH a
/// file the analysis read for an import on that line, `reaches PATH` one it read through another,
/// `governed PATH` its project file.
struct Stub;
/// A path at which no file lies.
const FAR: &str = "/no/such/folder/Far.rt";
/// A path that reads as an answer's `file` does for the stub's compiled-in text. No file lies there either.
const ODD: &str = "prelude:Stub.antt";
/// A path that reads as an answer's `file` does for the module that the stub's host built. No file lies there either.
const SHAM: &str = "built:Stub.M";
/// A path that is the bare name of the stub's compiled-in text. No file lies there either.
const TWIN: &str = "Stub.antt";
struct StubAnalysis {
    text: String,
    /// each file a `reads PATH` or `reaches PATH` line names: its path, the span of PATH on a
    /// `reads` line, and the file's length when analyzed (`None` if it was missing)
    read: Vec<(String, Option<Span>, Option<u64>)>,
    /// the file that a `governed PATH` line names, with its length likewise
    project: Option<(String, Option<u64>)>,
}
impl FrontEnd for Stub {
    fn name(&self) -> &str {
        "stub"
    }
    fn handles(&self, path: &str, _text: &str) -> bool {
        path.ends_with(".antt")
    }
    fn analyze(&self, _path: &str, text: &str) -> Box<dyn Analysis> {
        let (mut read, mut project) = (Vec::new(), None);
        let mut at = 0;
        for line in text.split_inclusive('\n') {
            let len_of = |path: &str| std::fs::metadata(path).ok().map(|m| m.len());
            if let Some(path) = line.trim_end().strip_prefix("reads ") {
                let start = at + "reads ".len();
                let span = Span::new(start, start + path.len());
                read.push((path.to_owned(), Some(span), len_of(path)));
            } else if let Some(path) = line.trim_end().strip_prefix("reaches ") {
                read.push((path.to_owned(), None, len_of(path)));
            } else if let Some(path) = line.trim_end().strip_prefix("governed ") {
                project = Some((path.to_owned(), len_of(path)));
            }
            at += line.len();
        }
        Box::new(StubAnalysis {
            text: text.to_owned(),
            read,
            project,
        })
    }
    /// The canonical form: no trailing spaces on any line; a text with a tab "does not parse", and one with a `?` is refused.
    fn format(&self, _path: &str, text: &str) -> Result<Option<String>, String> {
        if text.contains('?') {
            return Err("it asks".to_owned());
        }
        let lines = text.lines().map(|l| format!("{}\n", l.trim_end()));
        Ok((!text.contains('\t')).then(|| lines.collect()))
    }
}
impl StubAnalysis {
    fn words(&self) -> Vec<(Span, &str)> {
        let mut out = Vec::new();
        let mut start = None;
        for (i, c) in self.text.char_indices() {
            match (c.is_alphanumeric(), start) {
                (true, None) => start = Some(i),
                (false, Some(s)) => {
                    out.push((Span::new(s, i), &self.text[s..i]));
                    start = None;
                }
                _ => {}
            }
        }
        if let Some(s) = start {
            out.push((Span::new(s, self.text.len()), &self.text[s..]));
        }
        out
    }
}
impl Analysis for StubAnalysis {
    /// (one for each word `caught`)
    fn caught(&self) -> Vec<antt_ide::Caught> {
        (self.words().into_iter())
            .filter(|(_, w)| *w == "caught")
            .map(|_| antt_ide::Caught {
                module: "Stub.M".into(),
                declaration: "f".into(),
                during: "recording".into(),
                what: "an invariant broke".into(),
            })
            .collect()
    }
    fn diagnostics(&self) -> Vec<Diagnostic> {
        assert!(
            self.words().iter().all(|(_, w)| *w != "explode"),
            "the stub exploded"
        );
        self.words()
            .into_iter()
            .filter(|(_, w)| *w == "bad")
            .map(|(span, _)| Diagnostic {
                span,
                severity: Severity::Error,
                kind: "Stub".into(),
                message: "bad word".into(),
                // (every `def` in the file, as a place the message speaks of)
                related: (self.words().into_iter())
                    .filter(|(_, w)| *w == "def")
                    .map(|(span, _)| antt_ide::RelatedPlace {
                        span,
                        message: "a def".into(),
                    })
                    .collect(),
            })
            .collect()
    }
    fn tokens(&self) -> Vec<Token> {
        self.words()
            .into_iter()
            .map(|(span, w)| Token {
                span,
                kind: match w {
                    "def" => TokenKind::Definition,
                    "lemmas" => TokenKind::Ruleset,
                    _ => TokenKind::Variable,
                },
            })
            .collect()
    }
    fn definition(&self, offset: u32) -> Vec<DefSite> {
        let words = self.words();
        match words.iter().find(|(s, _)| s.contains(offset)) {
            Some((_, "use")) => words
                .iter()
                .filter(|(_, w)| *w == "def")
                .map(|(s, _)| DefSite::ThisFile(*s))
                .collect(),
            // (a word of the stub's own "prelude": declared at its second line's fifth column)
            Some((_, "given")) => vec![DefSite::BuiltIn {
                name: "Stub.antt",
                text: "-- the stub's\ndef given\n",
                span: Span::new(18, 23),
            }],
            // (an item of a module that a host built, and such a module as a whole)
            Some((_, "made")) => vec![DefSite::Built {
                module: "Stub.M".into(),
                name: Some("Stub.M.made".into()),
            }],
            Some((_, "maker")) => vec![DefSite::Built {
                module: "Stub.M".into(),
                name: None,
            }],
            // (a site that runs over the two lines)
            Some((_, "wide")) => vec![DefSite::BuiltIn {
                name: "Stub.antt",
                text: "-- the stub's\ndef given\n",
                span: Span::new(3, 23),
            }],
            Some((_, "far")) => vec![DefSite::OtherFile {
                path: FAR.into(),
                span: Span::new(8, 11),
            }],
            Some((_, "odd")) => vec![DefSite::OtherFile {
                path: ODD.into(),
                span: Span::new(0, 0),
            }],
            Some((_, "sham")) => vec![DefSite::OtherFile {
                path: SHAM.into(),
                span: Span::new(0, 0),
            }],
            Some((_, "twin")) => vec![DefSite::OtherFile {
                path: TWIN.into(),
                span: Span::new(0, 0),
            }],
            // (it declares itself)
            Some((s, "woven")) => vec![DefSite::ThisFile(*s)],
            _ => Vec::new(),
        }
    }
    fn made_from(&self, offset: u32) -> Option<DefSite> {
        let words = self.words();
        let (_, word) = words.iter().find(|(s, _)| s.contains(offset))?;
        // (from the first file of a `reads PATH` line, if there is one)
        let path = (self.read.first()).map_or_else(|| FAR.to_string(), |(path, ..)| path.clone());
        (*word == "woven").then(|| DefSite::OtherFile {
            path,
            span: Span::new(0, 2),
        })
    }
    /// (The word `glob` brings three names, the second of them unfoldable, and the word `idle` none.)
    fn brings(&self, offset: u32) -> Option<Vec<antt_ide::Brought>> {
        let words = self.words();
        let (at, word) = words.iter().find(|(s, _)| s.contains(offset))?;
        let name = |name: &str, kind: TokenKind, sites: Vec<DefSite>| antt_ide::Brought {
            unfoldable: name == "made",
            ..antt_ide::Brought::new(name.into(), kind, sites)
        };
        let far = DefSite::OtherFile {
            path: FAR.into(),
            span: Span::new(8, 11),
        };
        let made = DefSite::Built {
            module: "Stub.M".into(),
            name: Some("Stub.M.made".into()),
        };
        match *word {
            "glob" => Some(vec![
                name(
                    "far",
                    TokenKind::Constructor,
                    vec![far, DefSite::ThisFile(*at)],
                ),
                name("made", TokenKind::Definition, vec![made]),
                name("nowhere", TokenKind::Module, Vec::new()),
            ]),
            "idle" => Some(Vec::new()),
            _ => None,
        }
    }
    /// (The word `glob` joins two names, the first of them unfoldable, and the word `idle` none.)
    fn joins(&self, offset: u32) -> Option<Vec<antt_ide::Brought>> {
        let words = self.words();
        let (at, word) = words.iter().find(|(s, _)| s.contains(offset))?;
        let far = DefSite::OtherFile {
            path: FAR.into(),
            span: Span::new(8, 11),
        };
        let here = vec![DefSite::ThisFile(*at)];
        match *word {
            "glob" => Some(vec![
                antt_ide::Brought {
                    unfoldable: true,
                    ..antt_ide::Brought::new("routed".into(), TokenKind::Definition, vec![far])
                },
                antt_ide::Brought::new("kept".into(), TokenKind::Module, here),
            ]),
            "idle" => Some(Vec::new()),
            _ => None,
        }
    }
    /// (One path is listed twice, as an analysis may.)
    fn other_files(&self) -> Vec<String> {
        vec![FAR.into(), ODD.into(), FAR.into()]
    }
    fn hover(&self, offset: u32) -> Option<Hover> {
        let words = self.words();
        let (span, w) = words.into_iter().find(|(s, _)| s.contains(offset))?;
        // (`Word` counts as declared where the stub's "prelude" declares `given`)
        let mut declared_names = vec![antt_ide::NameInText {
            span: Span::new(w.len() + 3, w.len() + 7),
            site: DefSite::BuiltIn {
                name: "Stub.antt",
                text: "-- the stub's\ndef given\n",
                // (for the word `wide`, a site that runs over the two lines)
                span: Span::new(if w == "wide" { 3 } else { 18 }, 23),
            },
        }];
        // (the words `odd` and `twin` are themselves names in their hovers' texts)
        if w == "odd" || w == "twin" {
            let (span, site) = (Span::new(0, w.len()), self.definition(offset).remove(0));
            declared_names.insert(0, antt_ide::NameInText { span, site });
        }
        Some(Hover {
            span,
            declared: format!("{w} : Word"),
            instantiated: None,
            context: None,
            doc: None,
            declared_names,
            instantiated_names: Vec::new(),
            // (a word of the stub's that begins with `long` counts as cut, by the bound that its next letter names)
            declared_cut: w.strip_prefix("long").map(|by| match by.chars().next() {
                Some('t') => antt_ide::Cut::Type,
                Some('a') => antt_ide::Cut::Answer,
                Some('c') => antt_ide::Cut::Caller,
                _ => antt_ide::Cut::Display,
            }),
            instantiated_cut: None,
        })
    }
    /// A file counts as changed when its length differs from its length when the text was analyzed.
    fn changed_files(&mut self) -> Vec<ReadFile> {
        let changed =
            |path: &str, len: Option<u64>| std::fs::metadata(path).ok().map(|m| m.len()) != len;
        (self.read.iter())
            .filter(|(path, _, len)| changed(path, *len))
            .map(|(path, span, _)| ReadFile::Module {
                path: path.clone(),
                name: (std::path::Path::new(path).file_stem())
                    .map_or_else(String::new, |s| s.to_string_lossy().into_owned()),
                import: *span,
            })
            .chain(
                (self.project.iter())
                    .filter(|(path, len)| changed(path, *len))
                    .map(|(path, _)| ReadFile::Project {
                        path: Some(path.clone()),
                    }),
            )
            .collect()
    }
}

fn frame(msgs: &[Value]) -> Vec<u8> {
    let mut out = Vec::new();
    for m in msgs {
        write_message(&mut out, m).unwrap();
    }
    out
}

fn unframe(mut bytes: &[u8]) -> Vec<Value> {
    let mut out = Vec::new();
    while let Some(body) = read_message(&mut bytes).unwrap() {
        out.push(serde_json::from_slice(&body).unwrap());
    }
    out
}

fn session(msgs: &[Value]) -> (Vec<Value>, bool) {
    let input = frame(msgs);
    let mut output = Vec::new();
    let clean = run(&mut input.as_slice(), &mut output, &[&Stub]).unwrap();
    (unframe(&output), clean)
}

const URI: &str = "file:///tmp/t.antt";

#[test]
fn framing_round_trips_and_skips_other_headers() {
    let m = json!({"jsonrpc": "2.0", "method": "x", "params": {"s": "ünïcødé ⟨i⟩"}});
    let mut bytes = b"Content-Type: application/vscode-jsonrpc; charset=utf-8\r\n".to_vec();
    bytes.extend(frame(std::slice::from_ref(&m))); // Content-Type first, then the framed message's own headers
    // (the frame starts with Content-Length, so the combined header block has both fields)
    let got = unframe(&bytes);
    assert_eq!(got, vec![m]);
    assert!(read_message(&mut &b""[..]).unwrap().is_none());
    assert!(read_message(&mut &b"Content-Length: nope\r\n\r\n"[..]).is_err());
}

#[test]
fn positions_convert_both_ways_in_utf16_units() {
    let text = "ab\nλ x. 𝕀y\n";
    let idx = LineIndex::new(text);
    // '𝕀' is 4 bytes and 2 UTF-16 units; 'λ' 2 bytes, 1 unit
    let y = text.find('y').unwrap();
    assert_eq!(idx.position(y), (1, 7));
    assert_eq!(idx.offset(1, 7), y);
    assert_eq!(idx.offset(1, 99), text.len() - 1); // clamped to the line's end (before \n)
    assert_eq!(idx.offset(9, 0), text.len());
    assert_eq!(idx.position(0), (0, 0));
    assert_eq!(idx.line_span(1), (3, text.len() - 1));
}

/// A name declared in a text that is compiled into the front end: the command line says where in that
/// text, and the server, which has no file to send an editor to, answers as for a name with no place.
#[test]
fn a_built_in_names_place_is_for_the_command_line_alone() {
    fn lc(text: &str) -> Box<dyn Fn(usize) -> crate::info::Pos + '_> {
        Box::new(move |off| {
            let line = text[..off].matches('\n').count() + 1;
            (
                line,
                text[..off].rsplit('\n').next().unwrap().chars().count() + 1,
            )
        })
    }
    let i = crate::info::info(&[&Stub], "/t.antt", "given", 0, &lc).expect("handled");
    assert_eq!(
        i.json()["definitions"],
        json!([{"file": "prelude:Stub.antt", "in": "prelude", "name": "Stub.antt", "line": 2, "column": 5, "end_column": 10}])
    );
    assert!(
        i.render()
            .contains("  defined at:  prelude:Stub.antt:2:5\n")
    );
    let (out, _) = session(&[
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": "given"}}}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/definition",
               "params": {"textDocument": {"uri": URI}, "position": {"line": 0, "character": 1}}}),
        json!({"jsonrpc": "2.0", "id": 3, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
    ]);
    let answer = out.iter().find(|m| m["id"] == 2).expect("a response");
    assert_eq!(answer["result"], Value::Null, "{answer}");
    // an item of a module that a host built has no place in any text: it is given by its module and its whole name
    let i = crate::info::info(&[&Stub], "/t.antt", "made", 0, &lc).expect("handled");
    assert_eq!(
        i.json()["definitions"],
        json!([{"file": "built:Stub.M", "in": "built", "name": "Stub.M", "line": null, "column": null, "end_column": null, "item": "Stub.M.made"}])
    );
    assert!(
        i.render()
            .contains("  defined at:  Stub.M.made, in the built module Stub.M\n")
    );
    // (the module as a whole has no such key)
    let i = crate::info::info(&[&Stub], "/t.antt", "maker", 0, &lc).expect("handled");
    assert_eq!(
        i.json()["definitions"],
        json!([{"file": "built:Stub.M", "in": "built", "name": "Stub.M", "line": null, "column": null, "end_column": null}])
    );
    assert!(
        i.render()
            .contains("  defined at:  the built module Stub.M\n")
    );
}

/// A diagnostic that speaks of no place has no `relatedInformation` key at all.
#[test]
fn a_diagnostic_without_places_has_no_related_information() {
    let (out, _) = session(&[
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": "use bad"}}}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
    ]);
    let published = out
        .iter()
        .find(|m| m["method"] == "textDocument/publishDiagnostics")
        .expect("didOpen publishes");
    let d = &published["params"]["diagnostics"][0];
    assert_eq!(d["code"], "Stub");
    assert!(d.get("relatedInformation").is_none(), "{d}");
}

/// What the front end caught and went on from is shown in the editor: a warning for each, at the top of the document. (The server
/// published the front end's diagnostics alone, so a person at an editor saw nothing of it.)
#[test]
fn what_the_front_end_caught_is_a_diagnostic() {
    let published = |text: &str| -> Vec<Value> {
        let (out, _) = session(&[
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
                "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": text}}}),
            json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown"}),
            json!({"jsonrpc": "2.0", "method": "exit"}),
        ]);
        let published = (out.iter())
            .find(|m| m["method"] == "textDocument/publishDiagnostics")
            .expect("didOpen publishes");
        (published["params"]["diagnostics"].as_array())
            .expect("an array")
            .clone()
    };
    assert_eq!(published("def"), Vec::<Value>::new());
    let told = published("def\nbad caught caught");
    let codes: Vec<&Value> = told.iter().map(|d| &d["code"]).collect();
    assert_eq!(codes, ["Stub", "Caught", "Caught"]);
    for d in &told[1..] {
        assert_eq!(d["severity"], 2, "{d}");
        assert_eq!(
            d["range"]["start"],
            json!({"line": 0, "character": 0}),
            "{d}"
        );
        let said = d["message"].as_str().expect("words");
        assert!(
            said.contains("a bug in the tool, not a mistake in your source"),
            "{said}"
        );
        assert!(
            said.ends_with("In `f` of module `Stub.M`, during `recording`: an invariant broke"),
            "{said}"
        );
    }
}

/// A panic while a message is handled costs that message alone. A request is answered with an error. A notification has nothing to
/// answer, so the editor is asked to show the words. (They went to standard error alone.)
#[test]
fn a_panic_while_a_notification_is_handled_is_shown() {
    let (out, clean) = session(&[
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": "explode"}}}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
    ]);
    let shown = (out.iter())
        .find(|m| m["method"] == "window/showMessage")
        .expect("the editor is told");
    assert_eq!(shown["params"]["type"], 1, "{shown}");
    let said = shown["params"]["message"].as_str().expect("words");
    assert!(
        said.starts_with("antt lsp: internal error: the stub exploded"),
        "{said}"
    );
    // the session goes on
    assert!(
        out.iter().any(|m| m["id"] == 2 && m.get("error").is_none()),
        "{out:?}"
    );
    assert!(clean);
}

#[test]
fn a_scripted_session() {
    let text = "def x\nuse bad\n  use";
    let (out, clean) = session(&[
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": text}}}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/semanticTokens/full",
               "params": {"textDocument": {"uri": URI}}}),
        json!({"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
               "params": {"textDocument": {"uri": URI}, "position": {"line": 1, "character": 1}}}),
        json!({"jsonrpc": "2.0", "id": 4, "method": "textDocument/definition",
               "params": {"textDocument": {"uri": URI}, "position": {"line": 2, "character": 3}}}),
        json!({"jsonrpc": "2.0", "id": 5, "method": "textDocument/nope", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            "textDocument": {"uri": URI, "version": 2}, "contentChanges": [{"text": "def only"}]}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didClose",
               "params": {"textDocument": {"uri": URI}}}),
        json!({"jsonrpc": "2.0", "id": 6, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
    ]);
    assert!(clean, "shutdown before exit");
    let by_id = |id: i64| {
        out.iter()
            .find(|m| m["id"] == id)
            .expect("a response per request")
    };
    // initialize: the capabilities the extension relies on
    let caps = &by_id(1)["result"]["capabilities"];
    assert_eq!(caps["hoverProvider"], true);
    assert_eq!(caps["definitionProvider"], true);
    assert_eq!(caps["textDocumentSync"]["change"], 1);
    assert_eq!(caps["textDocumentSync"]["save"], true);
    let legend = caps["semanticTokensProvider"]["legend"]["tokenTypes"]
        .as_array()
        .unwrap();
    assert_eq!(legend.len(), TokenKind::ALL.len());
    assert_eq!(legend[TokenKind::Definition.index() as usize], "function");
    assert_eq!(legend[TokenKind::Ruleset.index() as usize], "macro");
    // didOpen published one diagnostic at "bad" (line 1, cols 4–7)
    let diags: Vec<&Value> = out
        .iter()
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .collect();
    assert_eq!(diags.len(), 3, "open, change, close each publish");
    assert_eq!(
        diags[0]["params"]["diagnostics"][0]["range"],
        json!({"start": {"line": 1, "character": 4}, "end": {"line": 1, "character": 7}})
    );
    assert_eq!(diags[0]["params"]["diagnostics"][0]["code"], "Stub");
    // (the places a diagnostic speaks of travel as LSP's relatedInformation, in this document)
    assert_eq!(
        diags[0]["params"]["diagnostics"][0]["relatedInformation"],
        json!([{
            "location": {"uri": URI, "range":
                {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 3}}},
            "message": "a def",
        }])
    );
    assert_eq!(
        diags[1]["params"]["diagnostics"],
        json!([]),
        "after the change: no bad word"
    );
    assert_eq!(
        diags[2]["params"]["diagnostics"],
        json!([]),
        "closing clears"
    );
    // tokens: def(0:0,3) x(0:4,1) use(1:0,3) bad(1:4,3) use(2:2,3), relative encoding
    let def = TokenKind::Definition.index();
    let var = TokenKind::Variable.index();
    assert_eq!(
        by_id(2)["result"]["data"],
        json!([
            0, 0, 3, def, 0, 0, 4, 1, var, 0, 1, 0, 3, var, 0, 0, 4, 3, var, 0, 1, 2, 3, var, 0
        ])
    );
    // hover on "use" (line 1): markdown with the declared type, and the word's range
    let h = &by_id(3)["result"];
    assert!(
        h["contents"]["value"]
            .as_str()
            .unwrap()
            .contains("use : Word")
    );
    assert_eq!(h["range"]["start"], json!({"line": 1, "character": 0}));
    // definition from the second "use" lands on "def": a one-element Location[]
    assert_eq!(
        by_id(4)["result"],
        json!([{"uri": URI, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 3}}}])
    );
    // unknown method
    assert_eq!(by_id(5)["error"]["code"], -32601);
    assert_eq!(by_id(6)["result"], Value::Null);
}

/// A server over the stub that checks the read files no more often than `every`; a fresh temporary
/// directory (named after `name`) holding `A.antt`, `B.antt` and `C.antt`, each containing "one";
/// and the text of a document, already opened, that has one diagnostic of its own, imports A, and
/// reaches B and C through other modules.
fn importing_session(
    name: &str,
    every: std::time::Duration,
) -> (Server<'static>, std::path::PathBuf, String) {
    // (leaked: the server borrows its front ends for as long as it lives)
    let front_ends: &'static [&'static dyn FrontEnd] =
        Box::leak(Box::new([&Stub as &dyn FrontEnd]));
    let dir = std::env::temp_dir().join(format!("antt-lsp-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for f in ["A", "B", "C", "project"] {
        std::fs::write(dir.join(format!("{f}.antt")), "one").unwrap();
    }
    let at = |f: &str| dir.join(format!("{f}.antt")).display().to_string();
    let text = format!(
        "def bad\nreads {}\nreaches {}\nreaches {}\ngoverned {}\n",
        at("A"),
        at("B"),
        at("C"),
        at("project")
    );
    let mut server = Server::new(front_ends).looking_every(every);
    server.handle(
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
    );
    let opened = server.handle(
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": text}}}),
    );
    assert_eq!(opened.len(), 1, "the open publishes once: {opened:?}");
    let own = &opened[0]["params"]["diagnostics"];
    assert_eq!(
        (own.as_array().map(Vec::len), &own[0]["code"]),
        (Some(1), &json!("Stub")),
        "the text's one diagnostic of its own: {opened:?}"
    );
    (server, dir, text)
}

fn hover_request() -> Value {
    json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover",
        "params": {"textDocument": {"uri": URI}, "position": {"line": 0, "character": 1}}})
}

fn save_notification() -> Value {
    json!({"jsonrpc": "2.0", "method": "textDocument/didSave",
        "params": {"textDocument": {"uri": URI}}})
}

/// The `ImportChanged` entries of the one `publishDiagnostics` among `out`.
fn import_changed(out: &[Value]) -> Vec<Value> {
    entries_coded("ImportChanged", out)
}

/// The entries with the code `code` of the one `publishDiagnostics` among `out`.
fn entries_coded(code: &str, out: &[Value]) -> Vec<Value> {
    let published: Vec<&Value> = (out.iter())
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .collect();
    assert_eq!(published.len(), 1, "one publish: {out:?}");
    (published[0]["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter())
    .filter(|d| d["code"] == code)
    .cloned()
    .collect()
}

#[test]
fn a_project_file_that_has_changed_has_an_entry_of_its_own_until_the_document_is_saved() {
    let (mut server, dir, _) = importing_session("project-file", std::time::Duration::ZERO);
    let project = dir.join("project.antt");
    std::fs::write(&project, "one more line").unwrap();
    let told = server.handle(hover_request());
    let entries = entries_coded("ProjectChanged", &told);
    let [entry] = entries.as_slice() else {
        panic!("one entry for the project file: {told:?}");
    };
    assert_eq!(import_changed(&told), Vec::<Value>::new(), "no import has");
    assert_eq!(entry["severity"], 3, "informational: {entry}");
    assert_eq!(
        entry["range"],
        json!({"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}),
        "at the top of the document, one character wide: {entry}"
    );
    assert_eq!(
        entry["message"].as_str().unwrap(),
        format!(
            "the project file (now {}), or one that it mounts, has changed since this document was analyzed, so the errors, hovers and definitions shown here may be out of date: save the document, even unchanged, to analyze it again",
            project.display()
        )
    );
    let once = server.handle(hover_request());
    assert_eq!(once.len(), 1, "told once, not at every message: {once:?}");
    std::fs::remove_file(&project).unwrap();
    let gone = entries_coded("ProjectChanged", &server.handle(hover_request()));
    assert!(
        (gone[0]["message"].as_str().unwrap())
            .contains("project.antt, no longer on disk) has changed since"),
        "told again, in the new words: {gone:?}"
    );
    let saved = server.handle(save_notification());
    assert_eq!(
        entries_coded("ProjectChanged", &saved),
        Vec::<Value>::new(),
        "the save analyzed the text again, and the entry is gone: {saved:?}"
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn an_import_changed_on_disk_is_reported_once_and_withdrawn_when_it_changes_back() {
    let (mut server, dir, _) = importing_session("reported-once", std::time::Duration::ZERO);
    let quiet = server.handle(hover_request());
    assert_eq!(
        quiet.len(),
        1,
        "nothing has changed on disk, only the response: {quiet:?}"
    );
    // (another length, so the stub sees it whatever the grain of the file system's clock)
    std::fs::write(dir.join("A.antt"), "one more line").unwrap();
    let told = server.handle(hover_request());
    assert_eq!(
        told.len(),
        2,
        "the response, then the document's diagnostics again: {told:?}"
    );
    assert_eq!(
        told[1]["params"]["diagnostics"][0]["code"], "Stub",
        "the document's own diagnostic is still there: {told:?}"
    );
    let entries = import_changed(&told);
    let [entry] = entries.as_slice() else {
        panic!("one entry for the one changed file: {entries:?}");
    };
    assert_eq!(entry["severity"], 3, "informational: {entry}");
    assert_eq!(
        entry["range"]["start"],
        json!({"line": 1, "character": 6}),
        "at the import: {entry}"
    );
    let message = entry["message"].as_str().unwrap();
    assert!(
        message.starts_with("module `A` (")
            && message.contains("save the document, even unchanged"),
        "it names the module and says what to do: {message}"
    );
    let once = server.handle(hover_request());
    assert_eq!(
        once.len(),
        1,
        "reported once, not at every message: {once:?}"
    );
    std::fs::write(dir.join("A.antt"), "one").unwrap();
    let withdrawn = server.handle(hover_request());
    assert_eq!(
        import_changed(&withdrawn),
        Vec::<Value>::new(),
        "changed back: the entry goes"
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn modules_reached_through_others_share_one_entry_and_a_vanished_file_is_said_to_be_gone() {
    let (mut server, dir, _) = importing_session("through-others", std::time::Duration::ZERO);
    std::fs::write(dir.join("B.antt"), "one more line").unwrap();
    std::fs::remove_file(dir.join("C.antt")).unwrap();
    let told = server.handle(hover_request());
    let entries = import_changed(&told);
    let [entry] = entries.as_slice() else {
        panic!("one entry for both: {entries:?}");
    };
    assert_eq!(
        entry["range"],
        json!({"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}),
        "at the top of the document, one character wide: {entry}"
    );
    let message = entry["message"].as_str().unwrap();
    assert!(
        message.starts_with("modules that this document depends on, `B` (")
            && message.contains("`C` (")
            && message.contains("C.antt, no longer on disk), have changed on disk"),
        "it names both and says which is gone: {message}"
    );
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn the_save_of_an_unedited_document_analyses_it_again_and_the_save_of_an_edited_one_does_not() {
    let (mut server, dir, text) = importing_session("save-reloads", std::time::Duration::ZERO);
    std::fs::write(dir.join("A.antt"), "one more line").unwrap();
    let out = server.handle(hover_request());
    assert_eq!(
        import_changed(&out).len(),
        1,
        "the changed import is reported before the save: {out:?}"
    );
    let saved = server.handle(save_notification());
    assert_eq!(
        import_changed(&saved),
        Vec::<Value>::new(),
        "the save analyzed the same text again, and the entry is gone: {saved:?}"
    );
    let again = server.handle(save_notification());
    assert_eq!(
        again.len(),
        1,
        "every save of an unedited document analyzes it: {again:?}"
    );
    // an edit is analyzed when it arrives, so the save that follows it is not
    let edited = format!("{text}def y\n");
    let changed = server.handle(
        json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
        "textDocument": {"uri": URI, "version": 2}, "contentChanges": [{"text": edited}]}}),
    );
    assert_eq!(changed.len(), 1, "the edit is analyzed: {changed:?}");
    let dropped = server.handle(save_notification());
    assert_eq!(
        dropped,
        Vec::<Value>::new(),
        "the save of the edited text does nothing"
