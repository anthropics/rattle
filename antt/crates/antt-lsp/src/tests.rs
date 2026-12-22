







































                        message: "a def".into(),
                        path: Some(path.clone()),
                        span,
                    "def" => TokenKind::Definition,
                    "far",
                    "lemmas" => TokenKind::Ruleset,
                    ..antt_ide::Brought::new("routed".into(), TokenKind::Definition, vec![far])
                    .collect(),
                    .filter(|(_, w)| *w == "def")
                    .filter(|(path, len)| changed(path, *len))
                    .map(|(path, _)| ReadFile::Project {
                    .map(|(span, _)| antt_ide::RelatedPlace {
                    .map_or_else(String::new, |s| s.to_string_lossy().into_owned()),
                    _ => TokenKind::Variable,
                    out.push((Span::new(s, i), &self.text[s..i]));
                    start = None;
                    TokenKind::Constructor,
                    unfoldable: true,
                    vec![far, DefSite::ThisFile(*at)],
                    })
                    }),
                "  brings:      constructor `far`, defined at {FAR} (position unavailable), /t.antt:1:1"
                "  joins leaf:  definition `routed`, defined at {FAR} (position unavailable), passed on unfoldable"
                "newText": "def x\nuse\n"}])
                "severity": "error", "kind": "Stub", "message": "bad word"}])
                "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": text}}}),
                (false, Some(s)) => {
                (self.project.iter())
                (true, None) => start = Some(i),
                ),
                .collect(),
                .filter(|(_, w)| *w == "def")
                .iter()
                .map(|(s, _)| DefSite::ThisFile(*s))
                .to_owned(),
                // (every `def` in the file, as a place the message speaks of)
                // (for the word `wide`, a site that runs over the two lines)
                _ => antt_ide::Cut::Display,
                _ => {}
                antt_ide::Brought {
                antt_ide::Brought::new("kept".into(), TokenKind::Module, here),
                crate::info::write_tokens_reading(&*a, "/t.antt", text, lc, read, &mut out)
                declaration: "f".into(),
                during: "recording".into(),
                far,
                import: *span,
                kind: "Stub".into(),
                kind: match w {
                kind: TokenKind::Comment,
                let span = Span::new(start, start + path.len());
                let start = at + "reads ".len();
                line,
                line,
                message: "bad word".into(),
                module: "Stub.M".into(),
                module: "Stub.M".into(),
                module: "Stub.M".into(),
                name(
                name("made", TokenKind::Definition, vec![made]),
                name("nowhere", TokenKind::Module, Vec::new()),
                name: "Stub.antt",
                name: "Stub.antt",
                name: "Stub.antt",
                name: (std::path::Path::new(path).file_stem())
                name: None,
                name: Some("Stub.M.made".into()),
                path: FAR.into(),
                path: ODD.into(),
                path: path.clone(),
                path: SHAM.into(),
                path: TWIN.into(),
                project = Some((path.to_owned(), len_of(path)));
                read.push((path.to_owned(), None, len_of(path)));
                read.push((path.to_owned(), Some(span), len_of(path)));
                related: (self.words().into_iter())
                severity: Severity::Error,
                Some('a') => antt_ide::Cut::Answer,
                Some('c') => antt_ide::Cut::Caller,
                Some('t') => antt_ide::Cut::Type,
                span,
                span,
                span: Span::new(0, 0),
                span: Span::new(0, 0),
                span: Span::new(0, 0),
                span: Span::new(0, self.0),
                span: Span::new(18, 23),
                span: Span::new(3, 23),
                span: Span::new(8, 11),
                span: Span::new(if w == "wide" { 3 } else { 18 }, 23),
                text: "-- the stub's\ndef given\n",
                text: "-- the stub's\ndef given\n",
                text: "-- the stub's\ndef given\n",
                text[..off].rsplit('\n').next().unwrap().chars().count() + 1,
                text[..off].rsplit('\n').next().unwrap().chars().count() + 1,
                what: "an invariant broke".into(),
                {"file": "/t.antt", "in": "file", "line": 1, "column": 1, "end_column": 5},
                {"file": "/t.antt", "in": "file", "line": 1, "column": 1, "end_column": 5},
                {"file": "built:Stub.M", "in": "built", "name": "Stub.M", "item": "Stub.M.made", "line": null, "column": null, "end_column": null},
                {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 3}}},
                }
                },
                },
               "params": {"textDocument": {"uri": "file:///tmp/notes.txt"}}}),
               "params": {"textDocument": {"uri": URI}, "position": {"line": 0, "character": 0}}}),
               "params": {"textDocument": {"uri": URI}, "position": {"line": 0, "character": 0}}}),
               "params": {"textDocument": {"uri": URI}, "position": {"line": 0, "character": 0}}}),
               "params": {"textDocument": {"uri": URI}, "position": {"line": 0, "character": 1}}}),
               "params": {"textDocument": {"uri": URI}, "position": {"line": 1, "character": 1}}}),
               "params": {"textDocument": {"uri": URI}, "position": {"line": 2, "character": 3}}}),
               "params": {"textDocument": {"uri": URI}}}),
               "params": {"textDocument": {"uri": URI}}}),
               "params": {"textDocument": {"uri": URI}}}),
            !matches!(home, Home::File(_)),
            "  brings:      definition `made`, defined at Stub.M.made, in the built module Stub.M, passed on unfoldable"
            "  brings:      module `nowhere`, which has no place".to_owned(),
            "  joins leaf:  module `kept`, defined at /t.antt:1:1".to_owned(),
            "/t.antt: internal checks of the tool failed while this file was analyzed, 1 time(s), and the analysis went on: some of its answers may be missing. That is a bug in the tool, not a mistake in your source. Please report the lines below, with the file, to the tool's owners.\n/t.antt:   in `f` of module `Stub.M` (recording): an invariant broke\n"
            "block"
            "caught",
            "diagnostics",
            "file",
            "files",
            "files_in",
            "given",
            "glob" => Some(vec![
            "glob" => Some(vec![
            "idle" => Some(Vec::new()),
            "idle" => Some(Vec::new()),
            "lines"
            "location": {"uri": URI, "range":
            "message": "a def",
            "params": {"textDocument": {"uri": URI}, "position": {"line": line, "character": 1}}})
            "prelude:Stub.antt",
            "refused",
            "textDocument": {"uri": "file:///tmp/notes.txt", "languageId": "text", "version": 1, "text": "def"}}}),
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": "aa\nbb\ncc\n"}}}),
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": "bad"}}}),
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": "explode"}}}),
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": "given"}}}),
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": "use bad"}}}),
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": "{- ab\n\ncd -}"}}}),
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": text}}}),
            "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": text}}}),
            "textDocument": {"uri": URI, "version": 2}, "contentChanges": [{"text": "aa\nbd\ncc\n"}]}}),
            "textDocument": {"uri": URI, "version": 2}, "contentChanges": [{"text": "def only"}]}}),
            "the project file (now {}), or one that it mounts, has changed since this document was analyzed, so the errors, hovers and definitions shown here may be out of date: save the document, even unchanged, to analyze it again",
            "the stub exploded"
            "version",
            "{d}"
            "{said}"
            "{said}"
            "{site}"
            "{within} {file} {name:?}"
            && message.contains("`C` (")
            && message.contains("C.antt, no longer on disk), have changed on disk"),
            && message.contains("save the document, even unchanged"),
            &j["files"],
            &j["files"],
            &j["files_in"],
            &j["files_in"],
            &j["hover"]["names"]["declared"]
            &j["hover"]["names"]["declared"]
            &json!("longish : Word"),
            &json!(["prelude:Stub.antt", ODD]),
            &json!(["prelude:Stub.antt"]),
            &json!([[0, 3, 0, null, null, null], [6, 10, 1, 2, 5, 10]])
            &json!([[0, 4, 0, null, null, null], [7, 11, 1, 2, 5, 10]])
            &json!([ODD, "prelude:Stub.antt"]),
            &json!([TWIN, "prelude:Stub.antt"]),
            &json!([{"in": "file"}, {"in": "prelude", "name": "Stub.antt"}]),
            &json!([{"in": "file"}, {"in": "prelude", "name": "Stub.antt"}]),
            &json!([{"in": "prelude", "name": "Stub.antt"}, {"in": "file"}])
            &json!([{"in": "prelude", "name": "Stub.antt"}])
            &json!({"declared": "display", "instantiated": null})
            &json!({"declared": [[6, 10, 0, 2, 5, 10]], "instantiated": []}),
            (
            (
            )
            )
            )
            ),
            ),
            ..antt_ide::Brought::new(name.into(), kind, sites)
            .as_str()
            .chain(
            .clone()
            .collect()
            .collect()
            .collect()
            .collect()
            .contains("  defined at:  prelude:Stub.antt:2:5\n")
            .contains("  defined at:  Stub.M.made, in the built module Stub.M\n")
            .contains("  defined at:  the built module Stub.M\n")
            .contains("project.antt, no longer on disk) has changed since"),
            .contains("use : Word")
            .expect("a response per request")
            .expect("a response per request")
            .expect("an array")
            .expect("didOpen publishes");
            .expect("written");
            .filter(|(_, w)| *w == "bad")
            .filter(|(_, w)| *w == "caught")
            .filter(|(path, _, len)| changed(path, *len))
            .find(|m| m["id"] == id)
            .find(|m| m["id"] == id)
            .find(|m| m["method"] == "textDocument/publishDiagnostics")
            .into_iter()
            .into_iter()
            .json();
            .map(|(path, span, _)| ReadFile::Module {
            .map(|(span, _)| Diagnostic {
            .map(|(span, w)| Token {
            .map(|_| antt_ide::Caught {
            .unwrap()
            .unwrap()
            // (a site that runs over the two lines)
            // (a word of the stub's own "prelude": declared at its second line's fifth column)
            // (a word of the stub's that begins with `long` counts as cut, by the bound that its next letter names)
            // (an item of a module that a host built, and such a module as a whole)
            // (it declares itself)
            0, 0, 3, def, 0, 0, 4, 1, var, 0, 1, 0, 3, var, 0, 0, 4, 3, var, 0, 1, 2, 3, var, 0
            ]),
            ]),
            ]},
            ]},
            ]},
            _ => None,
            _ => None,
            _ => Vec::new(),
            assert!(self.answers_at(at));
            assert!(self.answers_at(at));
            assert_eq!(here.as_ref(), Some(&all[of_the_file]));
            assert_eq!(i.homes[k].lent().file(), file.as_str().unwrap());
            assert_eq!(read(&entry).as_ref(), Some(&i.homes[k]), "{j}");
            at += line.len();
            at / 3 == self.0
            Box::new(BlockA(text.len()))
            Box::new(Near(at / 3))
            context: None,
            Cut::Display | Cut::Type | Cut::Answer | Cut::Caller,
            d["range"]["start"],
            declared: format!("{w} : Word"),
            declared_cut: w.strip_prefix("long").map(|by| match by.chars().next() {
            declared_names,
            declared_names.insert(0, antt_ide::NameInText { span, site });
            doc: None,
            entry["file"] = file.clone();
            format!(
            format!(
            Home::Prelude("Stub.antt".to_string()),
            Home::read(within, file, name),
            if let Some(path) = line.trim_end().strip_prefix("reads ") {
            instantiated: None,
            instantiated_cut: None,
            instantiated_names: Vec::new(),
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
            json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown"}),
            json!({"jsonrpc": "2.0", "method": "exit"}),
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            json!({"line": 0, "character": 0}),
            kind_named("")
            kind_named("DataType"),
            kind_named("function"),
            let (span, site) = (Span::new(0, w.len()), self.definition(offset).remove(0));
            let here = asked.as_object_mut().unwrap().remove(of_the_file);
            let len_of = |path: &str| std::fs::metadata(path).ok().map(|m| m.len());
            let line = text[..off].matches('\n').count() + 1;
            let line = text[..off].matches('\n').count() + 1;
            let mut entry = files_in[k].clone();
            match (c.is_alphanumeric(), start) {
            module: "Stub.M".into(),
            name: Some("Stub.M.made".into()),
            None
            None
            None => crate::info::write_tokens_of(&*a, "/t.antt", text, lc, &mut out),
            None,
            out.push((Span::new(s, self.text.len()), &self.text[s..]));
            panic!("one site: {j}")
            path,
            path: FAR.into(),
            path: FAR.into(),
            project,
            project.display()
            read,
            return Err("it asks".to_owned());
            said.contains("a bug in the tool, not a mistake in your source"),
            said.ends_with("In `f` of module `Stub.M`, during `recording`: an invariant broke"),
            self.0.borrow_mut().push((at, asked));
            self.words().iter().all(|(_, w)| *w != "explode"),
            Severity::Error | Severity::Warning | Severity::Information,
            severity_named("")
            severity_named("Error"),
            severity_named("hint"),
            site.get("name").is_some(),
            site: DefSite::BuiltIn {
            Some((_, "far")) => vec![DefSite::OtherFile {
            Some((_, "given")) => vec![DefSite::BuiltIn {
            Some((_, "made")) => vec![DefSite::Built {
            Some((_, "maker")) => vec![DefSite::Built {
            Some((_, "odd")) => vec![DefSite::OtherFile {
            Some((_, "sham")) => vec![DefSite::OtherFile {
            Some((_, "twin")) => vec![DefSite::OtherFile {
            Some((_, "use")) => words
            Some((_, "wide")) => vec![DefSite::BuiltIn {
            Some((s, "woven")) => vec![DefSite::ThisFile(*s)],
            Some(read) => {
            span,
            span: Span::new(0, 2),
            span: Span::new(8, 11),
            span: Span::new(8, 11),
            span: Span::new(w.len() + 3, w.len() + 7),
            text: text.to_owned(),
            true
            true
            unfoldable: name == "made",
            unreachable!("the server says where it asks")
            vec![Token {
            Vec::new()
            Vec::new()
            Vec::new()
            Vec::new()
            Vec::new()
            {"name": "far", "kind": "constructor", "unfoldable": false, "definitions": [
            {"name": "kept", "kind": "module", "unfoldable": false, "definitions": [
            {"name": "made", "kind": "definition", "unfoldable": true, "definitions": [
            {"name": "nowhere", "kind": "module", "unfoldable": false, "definitions": []},
            {"name": "routed", "kind": "definition", "unfoldable": true, "definitions": [far]},
            |line: &&str| line.starts_with("  brings: ") || line.starts_with("  joins leaf: ");
            |path: &str, len: Option<u64>| std::fs::metadata(path).ok().map(|m| m.len()) != len;
            }
            }
            }
            } else if let Some(path) = line.trim_end().strip_prefix("governed ") {
            } else if let Some(path) = line.trim_end().strip_prefix("reaches ") {
            })
            })
            })
            })
            }),
            },
            }]
            }],
            }],
            }],
            }],
            }],
            }],
            }],
            }],
        !info("def").render().contains("internal checks"),
        "after the change: no bad word"
        "at the import: {entry}"
        "at the top of the document, one character wide: {entry}"
        "at the top of the document, one character wide: {entry}"
        "changed back: the entry goes"
        "closing clears"
        "def bad\nreads {}\nreaches {}\nreaches {}\ngoverned {}\n",
        "every save of an unedited document analyzes it: {again:?}"
        "hover on a document that was never opened"
        "it names both and says which is gone: {message}"
        "it names the module and says what to do: {message}"
        "nothing has changed on disk, only the response: {quiet:?}"
        "params": {"textDocument": {"uri": OTHER}}}));
        "params": {"textDocument": {"uri": uri}, "options": {"tabSize": 8, "insertSpaces": true}}})
        "params": {"textDocument": {"uri": URI}, "position": {"line": 0, "character": 1}}})
        "params": {"textDocument": {"uri": URI}}})
        "reported once, not at every message: {once:?}"
        "stub"
        "textDocument": {"uri": OTHER, "languageId": "antt", "version": 1, "text": "def z"}}}),
        "textDocument": {"uri": OTHER, "version": 2}, "contentChanges": [{"text": "def zz"}]}}),
        "textDocument": {"uri": uri, "languageId": "antt", "version": 1, "text": text}}})
        "textDocument": {"uri": URI, "languageId": "antt", "version": 1, "text": text}}}),
        "textDocument": {"uri": URI, "version": 2}, "contentChanges": [{"text": edited}]}}),
        "textDocument": {"uri": URI, "version": 2}, "contentChanges": [{"text": edited}]}}),
        "the changed import is reported before the save: {out:?}"
        "the changed import is reported before the save: {out:?}"
        "the document's own diagnostic is still there: {told:?}"
        "the importing document is the one told: {seen:?}"
        "the one save analyzes the edited text again, and the entry is gone: {saved:?}"
        "the response, then the document's diagnostics again: {told:?}"
        "the save analyzed the same text again, and the entry is gone: {saved:?}"
        "the save analyzed the text again, and the entry is gone: {saved:?}"
        "the save of the edited text does nothing"
        "the text's one diagnostic of its own: {opened:?}"
        "told again, in the new words: {gone:?}"
        "within the interval nothing is looked at: {unseen:?}"
        "{out:?}"
        "{said}"
        "{said}"
        "{shown}"
        "{shown}"
        "{}",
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
        ("", "x", None),
        ("built", "built:x", None),
        ("built", "prelude:x", Some("x")),
        ("far", Home::File(FAR.to_string()), FAR),
        ("File", "x", None),
        ("file", "x", Some("x")),
        ("made", Home::Built("Stub.M".to_string()), "built:Stub.M"),
        ("module", "x", Some("x")),
        ("odd", Home::File(ODD.to_string()), ODD),
        ("prelude", "built:x", Some("x")),
        ("prelude", "prelude:x", None),
        ("prelude", "prelude:y", Some("x")),
        ("prelude", "x", Some("x")),
        ("sham", Home::File(SHAM.to_string()), SHAM),
        ("use", Home::File("/t.antt".to_string()), "/t.antt"),
        (&from_the_host["files"], &from_the_host["files_in"]),
        (&hover["declared"], &hover["cut"]),
        (&i.json()["caught"], &tokens("def caught")["caught"]),
        (&info("def").json()["caught"], &tokens("def")["caught"]),
        (&j["hover"]["names"], &j["files"], &j["files_in"]),
        (&none, &none)
        (&one, &one)
        (*word == "woven").then(|| DefSite::OtherFile {
        (crate::info::write_tokens(&[&Stub], "/t.antt", text, &lc, &mut out).expect("handled"))
        (gone[0]["message"].as_str().unwrap())
        (i.json().get("made_from"), &i.place.made_from),
        (line, column)
        (None, &None)
        (None, None, None)
        (None, None, None)
        (own.as_array().map(Vec::len), &own[0]["code"]),
        (path == FAR).then(|| "fn a\nfn far\n".to_string())
        (published["params"]["diagnostics"].as_array())
        (self.read.iter())
        (self.words().into_iter())
        (Some(1), &json!("Stub")),
        )
        )
        )
        )
        )
        )
        ) => (),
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
        .as_array()
        .as_array()
        .collect();
        .collect();
        .expect("a vector takes every write");
        .expect("a vector takes every write");
        .expect("didOpen publishes");
        .expect("the editor is told");
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .find(|m| m["method"] == "textDocument/publishDiagnostics")
        .find(|m| m["method"] == "window/showMessage")
        .iter()
        .iter()
        .iter())
        .json();
        .json();
        .json();
        .unwrap()
        .unwrap()
        .unwrap()
        .unwrap()
        .unwrap();
        // (`Word` counts as declared where the stub's "prelude" declares `given`)
        // (a file's path is `file` itself, and is not written twice)
        // (every hover of the stub names the one file, so the two lists of files are the same)
        // (from the first file of a `reads PATH` line, if there is one)
        // (the words `odd` and `twin` are themselves names in their hovers' texts)
        // a file no front end handles: opened, no diagnostics, empty tokens, hover is an error
        // dropped: a notification before initialize
        // the list of files that the names in a hover are bound in says the same of each entry
        1,
        1,
        1,
        1,
        1,
        1,
        2,
        [
        ]
        ] {
        ])
        ])
        ])
        ]);
        again.len(),
        ask("definition", 2),
        ask("hover", 0),
        ask("hover", 1),
        ask("hover", 2),
        ask("hover", 2),
        asked.borrow_mut().push(path.to_string());
        assert!(
        assert!(
        assert!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(*t, asked);
        assert_eq!(at(10).json().get(key), None);
        assert_eq!(at(5).json()[key], json!([]));
        assert_eq!(cut_named(cut_name(by)), Some(by));
        assert_eq!(d["severity"], 2, "{d}");
        assert_eq!(def.get(key), None);
        assert_eq!(files.len(), files_in.as_array().unwrap().len());
        assert_eq!(home.lent().file(), file);
        assert_eq!(i.files.len(), i.homes.len());
        assert_eq!(i.json()["hover"]["cut"]["declared"], by);
        assert_eq!(i.place.homes, std::slice::from_ref(&home), "{word}");
        assert_eq!(idle[key], json!([]));
        assert_eq!(kind_named(kind_name(kind)), Some(kind));
        assert_eq!(read(site), Some(home.clone()), "{site}");
        assert_eq!(refused.expect("a vector takes every write"), None);
        assert_eq!(refused.expect("a vector takes every write"), None);
        assert_eq!(severity_named(severity_name(severity)), Some(severity));
        assert_eq!(site["file"], file);
        at("A"),
        at("B"),
        at("C"),
        at("project")
        Box::leak(Box::new([&Stub as &dyn FrontEnd]));
        Box::new(move |off| (1, text[..off].chars().count() + 1))
        Box::new(move |off| {
        Box::new(move |off| {
        Box::new(StubAnalysis {
        Box::new(|off| (1, off + 1))
        by_id(1)["result"]["capabilities"]["documentFormattingProvider"],
        by_id(2)["result"],
        by_id(2)["result"]["data"],
        by_id(4)["result"],
        by_id(7)["error"],
        diags[0]["params"]["diagnostics"][0]["range"],
        diags[0]["params"]["diagnostics"][0]["relatedInformation"],
        diags[1]["params"]["diagnostics"],
        diags[2]["params"]["diagnostics"],
        dropped,
        entries_coded("ProjectChanged", &saved),
        entry["message"].as_str().unwrap(),
        entry["range"],
        entry["range"],
        entry["range"]["start"],
        fmt(2, URI),
        fmt(3, "file:///tmp/canonical.antt"),
        fmt(4, "file:///tmp/broken.antt"),
        fmt(5, "file:///tmp/notes.txt"),
        fmt(6, "file:///tmp/never-opened.antt"),
        fmt(7, "file:///tmp/refused.antt"),
        fn analyze(&self, _: &str, _: &str) -> Box<dyn Analysis> {
        fn analyze(&self, _: &str, text: &str) -> Box<dyn Analysis> {
        fn analyze_near(&self, _: &str, _: &str, at: u32, asked: bool) -> Box<dyn Analysis> {
        fn answers_at(&self, at: u32) -> bool {
        fn definition(&self, _: u32) -> Vec<DefSite> {
        fn definition(&self, at: u32) -> Vec<DefSite> {
        fn diagnostics(&self) -> Vec<Diagnostic> {
        fn diagnostics(&self) -> Vec<Diagnostic> {
        fn handles(&self, _: &str, _: &str) -> bool {
        fn handles(&self, _: &str, _: &str) -> bool {
        fn hover(&self, _: u32) -> Option<Hover> {
        fn hover(&self, at: u32) -> Option<Hover> {
        fn name(&self) -> &str {
        fn name(&self) -> &str {
        fn tokens(&self) -> Vec<Token> {
        fn tokens(&self) -> Vec<Token> {
        for (i, c) in self.text.char_indices() {
        for (k, file) in files.iter().enumerate() {
        for line in text.split_inclusive('\n') {
        for of_the_file in [
        format!(
        h["contents"]["value"]
        Home::read("prelude", "prelude:x", Some("x")),
        Home::read(within, file, site["name"].as_str()).map(Home::kept)
        hover_request(),
        i.json()["definitions"],
        i.json()["definitions"],
        i.json()["definitions"],
        i.json()["made_from"],
        i.json()["made_from"],
        i.render()
        i.render()
        i.render()
        if let Some(s) = start {
        if text.contains('?') {
        if w == "odd" || w == "twin" {
        import_changed(&out).len(),
        import_changed(&out).len(),
        import_changed(&saved),
        import_changed(&saved),
        import_changed(&withdrawn),
        info("def").render()
        j["definitions"],
        j["diagnostics"][0]["related"],
        json!([
        json!([
        json!([
        json!([0, 0, 5, c, 0, 2, 0, 5, c, 0])
        json!([[7, 11, 0, 1, 4, null]])
        json!([]),
        json!([]),
        json!([{
        json!([{"file": "/t.antt", "in": "file", "line": 1, "column": 1, "end_column": 4}])
        json!([{"file": "/t.antt", "in": "file", "line": 1, "column": 1, "end_column": 6}])
        json!([{"file": "built:Stub.M", "in": "built", "name": "Stub.M", "line": null, "column": null, "end_column": null, "item": "Stub.M.made"}])
        json!([{"file": "built:Stub.M", "in": "built", "name": "Stub.M", "line": null, "column": null, "end_column": null}])
        json!([{"file": "prelude:Stub.antt", "in": "prelude", "name": "Stub.antt", "line": 1, "column": 4, "end_column": null}])
        json!([{"file": "prelude:Stub.antt", "in": "prelude", "name": "Stub.antt", "line": 2, "column": 5, "end_column": 10}])
        json!([{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 2, "character": 0}},
        json!([{"start": {"line": 1, "column": 1}, "end": {"line": 1, "column": 4}, "message": "a def"}])
        json!([{"start": {"line": 1, "column": 5}, "end": {"line": 1, "column": 8},
        json!([{"uri": URI, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 3}}}])
        json!({"code": -32803, "message": "not formatted: it asks"})
        json!({"file": FAR, "in": "file", "line": 1, "column": 1, "end_column": 3})
        json!({"file": FAR, "in": "file", "line": 2, "column": 4, "end_column": 7})
        json!({"file": FAR, "in": "file", "line": null, "column": null, "end_column": null})
        json!({"file": FAR, "in": "file", "line": null, "column": null, "end_column": null})
        json!({"file": file, "in": "file", "line": 1, "column": 1, "end_column": 3})
        json!({"file": ODD, "in": "file", "line": null, "column": null, "end_column": null})
        json!({"jsonrpc": "2.0", "id": "four", "method": "textDocument/hover",
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}),
        json!({"jsonrpc": "2.0", "id": 1, "method": "textDocument/hover",
        json!({"jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {}}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "initialize", "params": {}}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/definition",
        json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/semanticTokens/full",
        json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/semanticTokens/full",
        json!({"jsonrpc": "2.0", "id": 2, "method": format!("textDocument/{what}"),
        json!({"jsonrpc": "2.0", "id": 3, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "id": 3, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
        json!({"jsonrpc": "2.0", "id": 3, "method": "textDocument/hover",
        json!({"jsonrpc": "2.0", "id": 4, "method": "textDocument/definition",
        json!({"jsonrpc": "2.0", "id": 4, "method": "textDocument/semanticTokens/full",
        json!({"jsonrpc": "2.0", "id": 5, "method": "textDocument/nope", "params": {}}),
        json!({"jsonrpc": "2.0", "id": 6, "method": "shutdown"}),
        json!({"jsonrpc": "2.0", "id": id, "method": "textDocument/formatting",
        json!({"jsonrpc": "2.0", "method": "exit"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
        json!({"jsonrpc": "2.0", "method": "exit"}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didClose",
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
        json!({"line": 1, "character": 6}),
        json!({"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}),
        json!({"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}),
        json!({"start": {"line": 1, "character": 4}, "end": {"line": 1, "character": 7}})
        keys(woven),
        let (_, word) = words.iter().find(|(s, _)| s.contains(offset))?;
        let (at, word) = words.iter().find(|(s, _)| s.contains(offset))?;
        let (at, word) = words.iter().find(|(s, _)| s.contains(offset))?;
        let (files, files_in) = (j["files"].as_array().unwrap(), &j["files_in"]);
        let (mut read, mut project) = (Vec::new(), None);
        let (out, _) = session(&[
        let (span, w) = words.into_iter().find(|(s, _)| s.contains(offset))?;
        let (within, file) = (site["in"].as_str()?, site["file"].as_str()?);
        let [site] = j["definitions"].as_array().expect("a list").as_slice() else {
        let at = t["token"]["span"][0].as_u64().expect("an offset") as usize;
        let changed =
        let column = text[..off].rsplit('\n').next().unwrap().chars().count() + 1;
        let far = DefSite::OtherFile {
        let far = DefSite::OtherFile {
        let here = vec![DefSite::ThisFile(*at)];
        let i = crate::info::info(&[&Stub], "/t.antt", &text, 0, &lines_and_columns).unwrap();
        let i = crate::info::info(&[&Stub], "/t.antt", word, 0, &lc).expect("handled");
        let j = i.json();
        let lc = &lines_and_columns;
        let line = text[..off].matches('\n').count() + 1;
        let lines = text.lines().map(|l| format!("{}\n", l.trim_end()));
        let made = DefSite::Built {
        let mut asked = crate::info::info(&[&Stub], "/t.antt", text, at, &lc)
        let mut at = 0;
        let mut declared_names = vec![antt_ide::NameInText {
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut start = None;
        let mut written = Vec::new();
        let name = |name: &str, kind: TokenKind, sites: Vec<DefSite>| antt_ide::Brought {
        let of_a_glob =
        let path = (self.read.first()).map_or_else(|| FAR.to_string(), |(path, ..)| path.clone());
        let published = (out.iter())
        let refused = crate::info::write_tokens(&[&Stub], path, text, &lc, &mut written)?;
        let refused = match read {
        let said = d["message"].as_str().expect("words");
        let shown = at(offset).render();
        let text = format!("{word} def");
        let words = self.words();
        let words = self.words();
        let words = self.words();
        let words = self.words();
        let words = self.words();
        lines(0),
        match *word {
        match *word {
        match words.iter().find(|(s, _)| s.contains(offset)) {
        message.starts_with("module `A` (")
        message.starts_with("modules that this document depends on, `B` (")
        none.json()["diagnostics"],
        Ok((!text.contains('\t')).then(|| lines.collect()))
        once.len(),
        open("file:///tmp/broken.antt", "def\tx\n"),
        open("file:///tmp/canonical.antt", "def x\n"),
        open("file:///tmp/notes.txt", "def x  \n"),
        open("file:///tmp/refused.antt", "def x?\n"),
        open(URI, "def x  \nuse\n"),
        out
        out.iter()
        out.iter()
        out.iter().any(|m| m["id"] == 2 && m.get("error").is_none()),
        out.iter().find(|m| m["id"] == 2).unwrap()["result"]["data"],
        out.push(serde_json::from_slice(&body).unwrap());
        out[2]["error"]["code"], -32600,
        panic!("one entry for both: {entries:?}");
        panic!("one entry for the one changed file: {entries:?}");
        panic!("one entry for the project file: {told:?}");
        panic!("three tokens: {answer}")
        panic!("two tokens: {answer}")
        path.ends_with(".antt")
        quiet.len(),
        row.as_object().unwrap().keys().cloned().collect()
        said.ends_with(
        said.starts_with("antt lsp: internal error: the stub exploded"),
        seen[0]["params"]["uri"], URI,
        self.words()
        self.words()
        serde_json::from_slice(&out).expect("JSON")
        serde_json::from_slice(&out).expect("JSON")
        shown.contains("  defined at:  built:Stub.M (position unavailable)\n"),
        shown.lines().filter(of_a_glob).map(str::to_owned).collect()
        shown.starts_with("/t.antt:1:1: ruleset `lemmas`\n  declared:    lemmas : Word\n"),
        site(&from_disk, 0),
        site(&from_the_host, 0),
        site(&from_the_host, 1),
        Some(Home::Prelude("x"))
        Some(Hover {
        Some(serde_json::from_slice::<Value>(&written).expect("JSON"))
        std::fs::write(dir.join(format!("{f}.antt")), "one").unwrap();
        these(&[&every_row_has[..], &["made_from"]].concat())
        told.len(),
        told[1]["params"]["diagnostics"][0]["code"], "Stub",
        true
        unseen.len(),
        vec![FAR.into(), ODD.into(), FAR.into()]
        Vec::<Value>::new(),
        Vec::<Value>::new(),
        Vec::<Value>::new(),
        Vec::<Value>::new(),
        Vec::<Value>::new(),
        wide["definitions"],
        wide["hover"]["names"]["declared"],
        woven["definitions"],
        woven["made_from"],
        write_message(&mut out, m).unwrap();
        || json!({"file": FAR, "in": "file", "line": null, "column": null, "end_column": null});
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
        };
        };
        };
        }])
        }];
    #[derive(Default)]
    (published[0]["params"]["diagnostics"]
    (server, dir, text)
    (unframe(&output), clean)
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
    .cloned()
    .collect()
    .filter(|d| d["code"] == code)
    // '𝕀' is 4 bytes and 2 UTF-16 units; 'λ' 2 bytes, 1 unit
    // (a name inside the hover's text. It is declared in the stub's "prelude", so `files` holds that text
    // (A new bound or severity stops this from compiling. It then goes into the list above, and into its reader's.)
    // (a path for which the host has no text)
    // (another length, so the stub sees it whatever the grain of the file system's clock)
    // (leaked: the server borrows its front ends for as long as it lives)
    // (the analysis lists one of the two paths twice)
    // (the frame starts with Content-Length, so the combined header block has both fields)
    // (the module as a whole has no such key)
    // (the places a diagnostic speaks of travel as LSP's relatedInformation, in this document)
    // (the places a diagnostic's message speaks of, with the words the editor shows for each;
    // (the words are antt's, not Rust's and not the editor legend's)
    // (what a glob brings is no name in a hover's text: it adds nothing to the list of those names' files)
    // a file and a compiled-in text whose one string is the same have a place each in `files`, and `files_in` tells them apart
    // a set of lemmas has no type: the line for what hover shows says so
    // a site that ends on a later line than it starts on has no end column
    // absent when none)
    // alone, and not /t.antt, which only the token's own definition names.)
    // already canonical: no edits; does not parse, or no front end: null; not open: an error
    // an edit is analyzed when it arrives, so the save that follows it is not
    // an item of a module that a host built has no place in any text: it is given by its module and its whole name
    // and its position in a file that is there
    // and so have a file and a compiled-in text of one name
    // another document, with an edit of its own
    // asked at one position, where the disk is read: the same key, and no position in a file that is not there
    // asked at one position, where the disk is read: the same key, and no position in a file that is not there
    // belongs to the file
    // between tokens: no token, maybe no hover; a file no front end reads: None
    // CRLF: the carriage return belongs to the line break
    // definition from the second "use" lands on "def": a one-element Location[]
    // didOpen published one diagnostic at "bad" (line 1, cols 4–7)
    // from an analysis that is already made: the same bytes
    // hover on "use" (line 1): markdown with the declared type, and the word's range
    // initialize: the capabilities the extension relies on
    // line 0: "{- ab" (5), line 1 empty (skipped), line 2: "cd -}" (5)
    // one edit over the whole text (two lines and the final line break: 0:0 to 2:0), options ignored
    // the definition itself: antt's word, not the editor legend's ("function")
    // the list of files and what each of them is, in one order: the compiled-in text that the first hover names, then the file that the second does
    // the save of the other, edited, document analyzes nothing, and still makes the server look
    // the session goes on
    // the text form goes by the same data: a file that cannot be read is no built module, whatever its path begins with
    // the whole file: at each token what the question at its first byte answers, and once what
    // tokens: def(0:0,3) x(0:4,1) use(1:0,3) bad(1:4,3) use(2:2,3), relative encoding
    // unknown method
    // what no answer writes is not read in part: another word; a name too few or too many; a `file` that says something else than the name
    // with the disk's own reader it is `write_tokens_of`
    /// (one for each word `caught`)
    /// (One path is listed twice, as an analysis may.)
    /// (The word `glob` brings three names, the second of them unfoldable, and the word `idle` none.)
    /// (The word `glob` joins two names, the first of them unfoldable, and the word `idle` none.)
    /// `reads` line, and the file's length when analyzed (`None` if it was missing)
    /// A file counts as changed when its length differs from its length when the text was analyzed.
    /// each file a `reads PATH` or `reaches PATH` line names: its path, the span of PATH on a
    /// The canonical form: no trailing spaces on any line; a text with a tab "does not parse", and one with a `?` is refused.
    /// the file that a `governed PATH` line names, with its length likewise
    ] {
    ] {
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    Analysis, DefSite, Diagnostic, FrontEnd, Hover, ReadFile, Severity, Span, Token, TokenKind,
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
    assert!(!answer["files"].as_array().unwrap().contains(&json!(FAR)));
    assert!(!clean, "exit without shutdown");
    assert!(!r.contains("elsewhere in the file"), "{r}");
    assert!(clean);
    assert!(clean);
    assert!(clean, "shutdown before exit");
    assert!(crate::info::info(&[&Stub], "/t.txt", text, 0, &lc).is_none());
    assert!(d.get("relatedInformation").is_none(), "{d}");
    assert!(d.render().starts_with("/t.antt:1:1: definition `def`"));
    assert!(i.render().contains(&marked), "{}", i.render());
    assert!(j["refused"].is_null(), "the file was analyzed: {j}");
    assert!(out[0]["result"]["capabilities"].is_object());
    assert!(out[1]["result"]["capabilities"].is_object());
    assert!(r.contains("  defined at:  /t.antt:1:1\n"), "{r}");
    assert!(r.contains("  type:        use : Word\n"), "{r}");
    assert!(r.contains("/t.antt:2:5: Stub: bad word\n"), "{r}");
    assert!(r.starts_with("/t.antt:2:1: variable `use`\n"), "{r}");
    assert!(read_message(&mut &b""[..]).unwrap().is_none());
    assert!(read_message(&mut &b"Content-Length: nope\r\n\r\n"[..]).is_err());
    assert!(shown.contains(&marked), "{shown}");
    assert!(sp.place.token.is_none() && sp.render().contains("no token here"));
    assert!(whole("/t.txt").is_none());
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
    assert_eq!((cut_named("Display"), cut_named("")), (None, None));
    assert_eq!(*asked.borrow(), [FAR, ODD]);
    assert_eq!(*lines.0.borrow(), asked);
    assert_eq!(answer["result"], Value::Null, "{answer}");
    assert_eq!(answer["version"], 3);
    assert_eq!(at(0).json()["brings"], brings(far_unread()));
    assert_eq!(at(0).json()["joins"], joins(far_unread()));
    assert_eq!(by_id(3)["result"], json!([]));
    assert_eq!(by_id(4)["result"], Value::Null);
    assert_eq!(by_id(5)["error"]["code"], -32601);
    assert_eq!(by_id(5)["result"], Value::Null);
    assert_eq!(by_id(6)["error"]["code"], -32600);
    assert_eq!(by_id(6)["result"], Value::Null);
    assert_eq!(caps["definitionProvider"], true);
    assert_eq!(caps["hoverProvider"], true);
    assert_eq!(caps["textDocumentSync"]["change"], 1);
    assert_eq!(caps["textDocumentSync"]["save"], true);
    assert_eq!(changed.len(), 1, "the edit is analyzed: {changed:?}");
    assert_eq!(codes, ["Stub", "Caught", "Caught"]);
    assert_eq!(d.json()["token"]["kind"], "definition");
    assert_eq!(d["code"], "Stub");
    assert_eq!(diags.len(), 3, "open, change, close each publish");
    assert_eq!(diags[0]["params"]["diagnostics"][0]["code"], "Stub");
    assert_eq!(entries.len(), 1, "a save is followed by a look: {seen:?}");
    assert_eq!(entry["severity"], 3, "informational: {entry}");
    assert_eq!(entry["severity"], 3, "informational: {entry}");
    assert_eq!(glob["brings"], brings(far_read()));
    assert_eq!(glob["joins"], joins(far_read()));
    assert_eq!(got, vec![m]);
    assert_eq!(h["range"]["start"], json!({"line": 1, "character": 0}));
    assert_eq!(idx.line_span(0), (0, 2));
    assert_eq!(idx.line_span(1), (3, text.len() - 1));
    assert_eq!(idx.line_span(1), (4, 6));
    assert_eq!(idx.offset(1, 7), y);
    assert_eq!(idx.offset(1, 99), text.len() - 1); // clamped to the line's end (before \n)
    assert_eq!(idx.offset(9, 0), text.len());
    assert_eq!(idx.position(0), (0, 0));
    assert_eq!(idx.position(y), (1, 7));
    assert_eq!(import_changed(&told), Vec::<Value>::new(), "no import has");
    assert_eq!(j["diagnostics"][0]["end"], json!({"line": 2, "column": 8}));
    assert_eq!(j["diagnostics"][0]["kind"], "Stub");
    assert_eq!(j["hover"]["declared"], "use : Word");
    assert_eq!(j["token"]["kind"], "variable");
    assert_eq!(keys(def), these(&every_row_has), "{def}");
    assert_eq!(kind_named("data-type"), Some(TokenKind::DataType));
    assert_eq!(legend.len(), TokenKind::ALL.len());
    assert_eq!(legend[TokenKind::Definition.index() as usize], "function");
    assert_eq!(legend[TokenKind::Ruleset.index() as usize], "macro");
    assert_eq!(lines(10), Vec::<String>::new());
    assert_eq!(lines(5), ["  brings:      nothing"]);
    assert_eq!(listed.len(), 4, "{all}");
    assert_eq!(made, asked);
    assert_eq!(of.expect("a vector takes every write"), None);
    assert_eq!(once.len(), 1, "told once, not at every message: {once:?}");
    assert_eq!(opened.len(), 1, "the open publishes once: {opened:?}");
    assert_eq!(out.len(), 4, "the early didOpen published nothing: {out:?}");
    assert_eq!(out.len(), 4, "the unhandled didOpen published nothing");
    assert_eq!(out[0]["error"]["code"], -32002);
    assert_eq!(out[1]["error"]["code"], -32600, "second initialize");
    assert_eq!(out[2]["result"], Value::Null);
    assert_eq!(out[3]["error"]["code"], -32600, "request after shutdown");
    assert_eq!(out[3]["id"], "four");
    assert_eq!(out[3]["result"]["data"], json!([]));
    assert_eq!(path_to_uri("/a/b c.antt"), "file:///a/b%20c.antt");
    assert_eq!(published("def"), Vec::<Value>::new());
    assert_eq!(published.len(), 1, "one publish: {out:?}");
    assert_eq!(set.json()["token"]["kind"], "ruleset");
    assert_eq!(shown["params"]["type"], 1, "{shown}");
    assert_eq!(uri_to_path("file:///a/b%20c.antt"), "/a/b c.antt");
    assert_eq!(uri_to_path("untitled:Untitled-1"), "untitled:Untitled-1");
    assert_eq!(uri_to_path(&path_to_uri("/tmp/λ.antt")), "/tmp/λ.antt");
    assert_eq!(written(Some(&disk)), from_disk);
    Box::new(move |off| {
    bytes.extend(frame(std::slice::from_ref(&m))); // Content-Type first, then the framed message's own headers
    const OTHER: &str = "file:///tmp/other.antt";
    crate::info::write_tokens_reading(&*a, "/t.antt", text, lc, &held, &mut out)
    crate::info::write_tokens_reading(&*a, "/t.antt", text, lc, &held, &mut out)
    entries_coded("ImportChanged", out)
    every: std::time::Duration,
    fn analyze(&self, _path: &str, text: &str) -> Box<dyn Analysis> {
    fn brings(&self, offset: u32) -> Option<Vec<antt_ide::Brought>> {
    fn caught(&self) -> Vec<antt_ide::Caught> {
    fn changed_files(&mut self) -> Vec<ReadFile> {
    fn definition(&self, offset: u32) -> Vec<DefSite> {
    fn diagnostics(&self) -> Vec<Diagnostic> {
    fn format(&self, _path: &str, text: &str) -> Result<Option<String>, String> {
    fn handles(&self, path: &str, _text: &str) -> bool {
    fn hover(&self, offset: u32) -> Option<Hover> {
    fn joins(&self, offset: u32) -> Option<Vec<antt_ide::Brought>> {
    fn lc(_: &str) -> Box<dyn Fn(usize) -> crate::info::Pos + '_> {
    fn lc(text: &str) -> Box<dyn Fn(usize) -> crate::info::Pos + '_> {
    fn lc(text: &str) -> Box<dyn Fn(usize) -> crate::info::Pos + '_> {
    fn lc(text: &str) -> Box<dyn Fn(usize) -> crate::info::Pos + '_> {
    fn made_from(&self, offset: u32) -> Option<DefSite> {
    fn name(&self) -> &str {
    fn other_files(&self) -> Vec<String> {
    fn tokens(&self) -> Vec<Token> {
    fn words(&self) -> Vec<(Span, &str)> {
    for (within, file, name) in [
    for (word, by) in [("longt", "type"), ("longa", "answer"), ("longc", "caller")] {
    for (word, home, file) in [
    for by in [Cut::Display, Cut::Type, Cut::Answer, Cut::Caller] {
    for d in &told[1..] {
    for f in ["A", "B", "C", "project"] {
    for key in ["brings", "joins"] {
    for key in ["brings", "joins"] {
    for kind in TokenKind::ALL {
    for m in msgs {
    for severity in [Severity::Error, Severity::Warning, Severity::Information] {
    for t in listed {
    impl Analysis for BlockA {
    impl Analysis for Near {
    impl FrontEnd for Block {
    impl FrontEnd for Lines {
    json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover",
    json!({"jsonrpc": "2.0", "method": "textDocument/didSave",
    let (mut asked, mut made) = (Vec::new(), Vec::new());
    let (mut server, dir, _) = importing_session("interval", hour);
    let (mut server, dir, _) = importing_session("project-file", std::time::Duration::ZERO);
    let (mut server, dir, _) = importing_session("reported-once", std::time::Duration::ZERO);
    let (mut server, dir, _) = importing_session("through-others", std::time::Duration::ZERO);
    let (mut server, dir, text) = importing_session("edited-save", std::time::Duration::ZERO);
    let (mut server, dir, text) = importing_session("save-reloads", std::time::Duration::ZERO);
    let (out, _) = session(&[
    let (out, _) = session(&[
    let (out, _) = session(&[
    let (out, _) = session(&[
    let (out, clean) = session(&[
    let (out, clean) = session(&[
    let (out, clean) = session(&[
    let (out, clean) = session(&[
    let [entry] = entries.as_slice() else {
    let [entry] = entries.as_slice() else {
    let [entry] = entries.as_slice() else {
    let [glob, idle, def] = answer["tokens"].as_array().expect("a list").as_slice() else {
    let [woven, def] = answer["tokens"].as_array().expect("a list").as_slice() else {
    let _ = crate::info::write_tokens(&[&Stub], "/t.antt", text, &lc, &mut asked);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_file(&file);
    let _every_value_is_listed = |by: Cut, severity: Severity| match (by, severity) {
    let a = Stub.analyze("/t.antt", text);
    let a = Stub.analyze("/t.antt", text);
    let a = Stub.analyze("/t.antt", text);
    let a = Stub.analyze("/t.antt", text);
    let again = server.handle(save_notification());
    let all = whole("/t.antt").expect("handled");
    let answer = out.iter().find(|m| m["id"] == 2).expect("a response");
    let answer: Value = serde_json::from_slice(&out).expect("JSON");
    let answer: Value = serde_json::from_slice(&out).expect("JSON");
    let ask = |what: &str, line: u32| {
    let asked = [(0, false), (7, true), (4, false), (7, true)];
    let asked = std::cell::RefCell::new(Vec::new());
    let at = |f: &str| dir.join(format!("{f}.antt")).display().to_string();
    let at = |offset: usize| crate::info::info(&[&Stub], "/t.antt", text, offset, lc).unwrap();
    let brings = |far: Value| {
    let by_id = |id: i64| {
    let by_id = |id: i64| {
    let c = TokenKind::Comment.index();
    let caps = &by_id(1)["result"]["capabilities"];
    let changed = server.handle(
    let clean = run(&mut input.as_slice(), &mut output, &[&Stub]).unwrap();
    let codes: Vec<&Value> = told.iter().map(|d| &d["code"]).collect();
    let d = &published["params"]["diagnostics"][0];
    let d = crate::info::info(&[&Stub], "/t.antt", text, 0, &lc).unwrap();
    let def = TokenKind::Definition.index();
    let diags: Vec<&Value> = out
    let dir = std::env::temp_dir().join(format!("antt-lsp-{name}-{}", std::process::id()));
    let disk = |path: &str| std::fs::read_to_string(path).ok();
    let dropped = server.handle(save_notification());
    let edited = format!("{text}def y\n");
    let edited = format!("{text}def y\n");
    let entries = entries_coded("ProjectChanged", &told);
    let entries = import_changed(&seen);
    let entries = import_changed(&told);
    let entries = import_changed(&told);
    let every_row_has = ["line", "column", "token", "definitions", "hover"];
    let far_read = || json!({"file": FAR, "in": "file", "line": 2, "column": 4, "end_column": 7});
    let far_unread =
    let file = file.display().to_string();
    let file = std::env::temp_dir().join(format!("antt-lsp-made-from-{}", std::process::id()));
    let fmt = |id: i64, uri: &str| {
    let from_disk = written(None);
    let from_the_host = written(Some(&held));
    let front_ends: &'static [&'static dyn FrontEnd] =
    let gone = entries_coded("ProjectChanged", &server.handle(hover_request()));
    let got = unframe(&bytes);
    let h = &by_id(3)["result"];
    let held = |path: &str| (path == FAR).then(|| "fn a\nfn far\n".to_string());
    let held = |path: &str| (path == FAR).then(|| "fn a\nfn far\n".to_string());
    let held = |path: &str| {
    let hour = std::time::Duration::from_secs(3600);
    let hover = &i.json()["hover"];
    let i = crate::info::info(&[&Stub], "/t.antt", "given", 0, &lc).expect("handled");
    let i = crate::info::info(&[&Stub], "/t.antt", "made", 0, &lc).expect("handled");
    let i = crate::info::info(&[&Stub], "/t.antt", "maker", 0, &lc).expect("handled");
    let i = crate::info::info(&[&Stub], "/t.antt", "sham", 0, &lines_and_columns).unwrap();
    let i = crate::info::info(&[&Stub], "/t.antt", &text, 0, lc).unwrap();
    let i = crate::info::info(&[&Stub], "/t.antt", text, 0, &lc).expect("handled");
    let i = crate::info::info(&[&Stub], "/t.antt", text, 0, lc).unwrap();
    let i = crate::info::info(&[&Stub], "/t.antt", text, 6, lc).unwrap();
    let i = crate::info::info(&[&Stub], "/t.antt", text, use_at, &lc).expect("handled");
    let i = info("def caught");
    let idx = LineIndex::new("ab\r\ncd");
    let idx = LineIndex::new(text);
    let info = |text: &str| crate::info::info(&[&Stub], "/t.antt", text, 0, &lc).expect("handled");
    let input = frame(&[
    let input = frame(&[
    let input = frame(msgs);
    let j = crate::info::info(&[&Stub], "/t.antt", "odd", 0, &lines_and_columns)
    let j = crate::info::info(&[&Stub], "/t.antt", "twin", 0, &lines_and_columns)
    let j = i.json();
    let joins = |far: Value| {
    let keys = |row: &Value| -> std::collections::BTreeSet<String> {
    let lc = &lines_and_columns;
    let lc = &lines_and_columns;
    let legend = caps["semanticTokensProvider"]["legend"]["tokenTypes"]
    let lines = Lines::default();
    let lines = |offset: usize| -> Vec<String> {
    let listed = all["tokens"].as_array().expect("a list");
    let m = json!({"jsonrpc": "2.0", "method": "x", "params": {"s": "ünïcødé ⟨i⟩"}});
    let marked = format!("longish : Word{}", antt_ide::CUT_MARKER);
    let message = entry["message"].as_str().unwrap();
    let message = entry["message"].as_str().unwrap();
    let mut bytes = b"Content-Type: application/vscode-jsonrpc; charset=utf-8\r\n".to_vec();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut output = Vec::new();
    let mut output = Vec::new();
    let mut server = Server::new(front_ends).looking_every(every);
    let none = crate::info::info(&[&Stub], "/t.antt", "use bad", 0, &lc).unwrap();
    let none = serde_json::json!([]);
    let of = crate::info::write_tokens_of(&*a, "/t.antt", text, &lc, &mut made);
    let once = server.handle(hover_request());
    let once = server.handle(hover_request());
    let one = serde_json::json!([{"module": "Stub.M", "declaration": "f", "during": "recording", "what": "an invariant broke"}]);
    let open = |uri: &str, text: &str| {
    let opened = server.handle(
    let out = server.handle(hover_request());
    let out = server.handle(hover_request());
    let out = unframe(&output);
    let own = &opened[0]["params"]["diagnostics"];
    let project = dir.join("project.antt");
    let published = out
    let published = |text: &str| -> Vec<Value> {
    let published: Vec<&Value> = (out.iter())
    let quiet = server.handle(hover_request());
    let r = i.render();
    let read = |site: &Value| {
    let said = i.render();
    let said = shown["params"]["message"].as_str().expect("words");
    let saved = server.handle(save_notification());
    let saved = server.handle(save_notification());
    let saved = server.handle(save_notification());
    let seen = server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didSave",
    let set = crate::info::info(&[&Stub], "/t.antt", "lemmas", 0, &lc).unwrap();
    let shown = (out.iter())
    let shown = (out.iter().find(|m| m["id"] == 2)).expect("the hover's answer");
    let shown = i.render();
    let shown = set.render();
    let shown = shown["result"]["contents"]["value"].as_str().expect("text");
    let site = |answer: &Value, k: usize| answer["tokens"][k]["definitions"][0].clone();
    let sp = crate::info::info(&[&Stub], "/t.antt", text, 3, &lc).unwrap();
    let text = "ab\nλ x. 𝕀y\n";
    let text = "def x\nuse bad";
    let text = "def x\nuse bad\n  use";
    let text = "far odd";
    let text = "glob idle def";
    let text = "longish";
    let text = "woven def";
    let text = format!(
    let text = format!("woven def\nreads {file}");
    let these = |keys: &[&str]| keys.iter().map(|key| key.to_string()).collect();
    let tokens = |text: &str| -> serde_json::Value {
    let told = published("def\nbad caught caught");
    let told = server.handle(hover_request());
    let told = server.handle(hover_request());
    let told = server.handle(hover_request());
    let unseen = server.handle(hover_request());
    let use_at = text.find("use").unwrap();
    let var = TokenKind::Variable.index();
    let whole = |path| {
    let wide = crate::info::info(&[&Stub], "/t.antt", "wide", 0, &lc)
    let withdrawn = server.handle(hover_request());
    let written = |read: Option<crate::info::TextAt<'_>>| -> Value {
    let y = text.find('y').unwrap();
    name: &str,
    out
    out
    project: Option<(String, Option<u64>)>,
    read: Vec<(String, Option<Span>, Option<u64>)>,
    run(&mut input.as_slice(), &mut output, &[&Block]).unwrap();
    run(&mut input.as_slice(), &mut Vec::new(), &[&lines]).unwrap();
    server.handle(
    server.handle(
    server.handle(
    server.handle(
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_file(&project).unwrap();
    std::fs::remove_file(dir.join("C.antt")).unwrap();
    std::fs::write(&file, "fn a\nfn far\n").expect("written");
    std::fs::write(&project, "one more line").unwrap();
    std::fs::write(dir.join("A.antt"), "one more line").unwrap();
    std::fs::write(dir.join("A.antt"), "one more line").unwrap();
    std::fs::write(dir.join("A.antt"), "one more line").unwrap();
    std::fs::write(dir.join("A.antt"), "one more line").unwrap();
    std::fs::write(dir.join("A.antt"), "one").unwrap();
    std::fs::write(dir.join("B.antt"), "one more line").unwrap();
    struct Block;
    struct BlockA(usize);
    struct Lines(std::cell::RefCell<Vec<(u32, bool)>>);
    struct Near(u32);
    text: String,
    use antt_ide::Cut;
    use crate::info::Home;
    use crate::info::{cut_name, cut_named, kind_name, kind_named, severity_name, severity_named};
    use crate::server::{path_to_uri, uri_to_path};
    while let Some(body) = read_message(&mut bytes).unwrap() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[test]
) -> (Server<'static>, std::path::PathBuf, String) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A scripted editor session against a stub front end: framing, the request loop, position
//! and token encoding, and the protocol shapes the editor relies on.
/// "woven" was made from a place in the first; a line `reads PATH` makes PATH a
/// `governed PATH` its project file.
/// A diagnostic that speaks of no place has no `relatedInformation` key at all.
/// A front end that answers on one line alone is asked again for another line, once.
/// A host whose texts are no files hands the writer their texts ([`crate::info::write_tokens_reading`]): a place in one then has its line and
/// A name declared in a text that is compiled into the front end: the command line says where in that
/// A panic while a message is handled costs that message alone. A request is answered with an error. A notification has nothing to
/// A path at which no file lies.
/// A path that is the bare name of the stub's compiled-in text. No file lies there either.
/// A path that reads as an answer's `file` does for the module that the stub's host built. No file lies there either.
/// A path that reads as an answer's `file` does for the stub's compiled-in text. No file lies there either.
/// A server over the stub that checks the read files no more often than `every`; a fresh temporary
/// A text that is cut says so beside it for a program, in the JSON, and after it for a person, in `antt info`'s
/// and the text of a document, already opened, that has one diagnostic of its own, imports A, and
/// answer, so the editor is asked to show the words. (They went to standard error alone.)
/// antt's lines and columns, near enough for the stub's texts.
/// columns, which it has not where the disk is asked for a file that is not there. Each path is asked for once, and the disk is not asked.
/// definition for the word "use" pointing at the word "def"; the words "far", "odd", "sham" and "twin" are declared in other files ([`FAR`], [`ODD`], [`SHAM`], [`TWIN`]), and
/// definitions. The key stands only where the front end says so.
/// directory (named after `name`) holding `A.antt`, `B.antt` and `C.antt`, each containing "one";
/// Each closed set of words that an answer writes has a reader beside its writer: every value's word reads back as that value, no two values
/// file the analysis read for an import on that line, `reaches PATH` one it read through another,
/// of a definition's, and whether it comes unfoldable. A glob that brings nothing has the empty list, and the key stands only where the front end says so. For a
/// published the front end's diagnostics alone, so a person at an editor saw nothing of it.)
/// reaches B and C through other modules.
/// Reports what it is told to: one diagnostic on "bad" (and a panic, when asked for them, at "explode"), tokens for every word, hover and
/// share a word, and a word that no answer writes is none.
/// state reads back as the [`crate::info::Home`] that the answer was written from. A file whose path begins `prelude:` is a file.
/// terminal each name has a line, which says so if the name is passed on unfoldable. What a glob joins ([`Analysis::joins`]) has a key of the same form, and a
/// terminal has no line where that list is empty.
/// text form and in the editor's hover.
/// text, and the server, which has no file to send an editor to, answers as for a name with no place.
/// The `ImportChanged` entries of the one `publishDiagnostics` among `out`.
/// The entries with the code `code` of the one `publishDiagnostics` among `out`.
/// What a declaration was made from ([`Analysis::made_from`]) has a key of its own, in the form of a definition's site, and is not one of the
/// What a glob brings ([`Analysis::brings`]) has a key of its own: a list with, for each name, the name, its kind in an answer's word, its sites in the form
/// What a site lies in is said as data, beside the one string that a person reads: `in`, and the bare `name` of what is no file. What the keys
/// What the front end caught ([`Analysis::caught`]) stands in both forms for a program, always, and in the text where there is any.
/// What the front end caught and went on from is shown in the editor: a warning for each, at the top of the document. (The server
const FAR: &str = "/no/such/folder/Far.rt";
const ODD: &str = "prelude:Stub.antt";
const SHAM: &str = "built:Stub.M";
const TWIN: &str = "Stub.antt";
const URI: &str = "file:///tmp/t.antt";
fn a_built_in_names_place_is_for_the_command_line_alone() {
fn a_cut_text_says_so_beside_it_for_a_program_and_after_it_for_a_person() {
fn a_diagnostic_without_places_has_no_related_information() {
fn a_host_gives_the_texts_in_which_places_are_counted() {
fn a_panic_while_a_notification_is_handled_is_shown() {
fn a_place_far_from_the_edit_is_analyzed_when_it_is_asked_about() {
fn a_project_file_that_has_changed_has_an_entry_of_its_own_until_the_document_is_saved() {
fn a_scripted_session() {
fn a_site_says_what_it_lies_in_and_the_keys_read_back() {
fn an_import_changed_on_disk_is_reported_once_and_withdrawn_when_it_changes_back() {
fn each_word_of_an_answer_reads_back_as_what_it_was_written_for() {
fn entries_coded(code: &str, out: &[Value]) -> Vec<Value> {
fn formatting_replaces_the_whole_document_or_does_nothing() {
fn frame(msgs: &[Value]) -> Vec<u8> {
fn framing_round_trips_and_skips_other_headers() {
fn hover_request() -> Value {
fn import_changed(out: &[Value]) -> Vec<Value> {
fn importing_session(
fn info_renders_the_same_answers_for_the_command_line() {
fn lifecycle_after_shutdown_and_crlf_lines() {
fn lines_and_columns(text: &str) -> Box<dyn Fn(usize) -> crate::info::Pos + '_> {
fn modules_reached_through_others_share_one_entry_and_a_vanished_file_is_said_to_be_gone() {
fn multi_line_tokens_are_split_per_line() {
fn positions_convert_both_ways_in_utf16_units() {
fn requests_before_initialize_and_on_unknown_documents() {
fn save_notification() -> Value {
fn session(msgs: &[Value]) -> (Vec<Value>, bool) {
fn the_files_are_checked_no_more_often_than_asked_except_after_a_save() {
fn the_save_of_an_edited_document_analyses_it_again_only_if_a_file_it_read_has_changed() {
fn the_save_of_an_unedited_document_analyses_it_again_and_the_save_of_an_edited_one_does_not() {
fn unframe(mut bytes: &[u8]) -> Vec<Value> {
fn uris_and_paths() {
fn what_a_declaration_was_made_from_has_a_key_of_its_own() {
fn what_a_glob_brings_has_a_key_of_its_own() {
fn what_the_front_end_caught_is_a_diagnostic() {
fn what_the_front_end_caught_is_told_by_info_and_tokens() {
impl Analysis for StubAnalysis {
impl FrontEnd for Stub {
impl StubAnalysis {
struct Stub;
struct StubAnalysis {
use antt_ide::{
use crate::{LineIndex, Server, read_message, run, write_message};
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
};
