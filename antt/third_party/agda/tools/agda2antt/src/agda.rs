

























































                                "Agda answered, but the value record did not arrive".into(),
                                "the library has a module named {WORK_NS}.{own} ({}): agda2antt writes a module of its own under that name into the work directory, and Agda refuses two modules of one name, whichever module you ask agda2antt to dump. Rename that module",
                                && n == k
                                crate::sample::read_value_record(line, &types)
                                file.display()
                                format!(" (kept in {})", partial.display())
                                String::new()
                                types.insert(c, d);
                                value = Some(v);
                            "after {records} record(s), the last for {n}{}",
                            "Agda ended while it evaluated this term (out of memory, or a crash): more seconds will not help".into(),
                            "agda2antt: dropping seed {tok} (not in scope from an importer); retry {}",
                            "no answer from Agda within {} s",
                            "no term from this one on could be evaluated: Agda did not start, or the module that imports every term's modules did not load (one import that Agda cannot find or check is enough): {why}"
                            )
                            ),
                            .into());
                            attempt + 1
                            cap.as_secs()
                            if kept {
                            if let Some((c, d)) = crate::sample::read_ctor_record(line) {
                            None => Outcome::Error(
                            return Err(format!(
                            Some(Err(why)) => Outcome::Error(why),
                            Some(Ok(v)) => Outcome::Value(v),
                            {
                            }
                            }
                            } else if let Some((n, v)) =
                            } else {
                        "agda could not show the contents of {full}: {why}"
                        "agda could not {to}: while it loaded what that needs, {how}"
                        "agda could not {to}: {} while it loaded what that needs",
                        "agda",
                        "cannot remove {}, which an older agda2antt left in the work directory and which would clash with a library's module of that name: {e}",
                        "lagda",
                        "lagda.md",
                        "lagda.org",
                        "lagda.rst",
                        "lagda.tex",
                        "lagda.tree",
                        "lagda.typ",
                        "the dump of {module} has {entries} records but the macro counted {declared:?}"
                        )
                        ));
                        );
                        );
                        );
                        .into(),
                        .ok()
                        .parse::<usize>()
                        .strip_suffix(')')?
                        break match value.take() {
                        break Outcome::NotEvaluated(
                        break Outcome::NotEvaluated(format!(
                        break;
                        eprintln!(
                        for line in msg.lines() {
                        format!(
                        Heard::Contents { names, modules } => break Ok((names, modules)),
                        Heard::Done(_) | Heard::Record(_) => {}
                        Heard::Ended => break Err(session.ended()),
                        Heard::Failed(why) => break Err(why),
                        Heard::Silence => break Err(silent_for(cap)),
                        if file.exists() {
                        let file = dir.join(WORK_NS).join(format!("{own}.{ext}"));
                        let why = format!(
                        out.extend(asks[k..].iter().map(|_| Outcome::Error(why.clone())));
                        path.display()
                        s.end();
                        s.end();
                        self.plain.pop_front();
                        session = None;
                        session = None;
                        silent_for(quiet)
                        text.push('\n');
                        }
                        }
                        };
                    "Agda had ended before this term was sent to it (out of memory, or a crash, after the term before); asking for this term again may give its value".into(),
                    "Agda printed nothing: a process that the system ends, for its memory or by a signal, says nothing".to_string()
                    "Agda showed no error and wrote nothing to stderr".to_string()
                    "agda2antt: dropping seed {tok} (Agda error at its line of the generated module {WORK_NS}.Dump: {}); retry {}",
                    "agda2antt: removed {} (written by an older agda2antt; agda2antt now writes its own modules under {WORK_NS}/)",
                    "it has no 'name:' field, which agda2antt needs for the generated library's 'depend:' line"
                    "line {}: a field's name is one word before ':', found {header:?}",
                    "line {}: the field '{field}' is given twice",
                    "{module}: Agda ended with {ended} {last}: {first}\n(the generated module {WORK_NS}.Dump; all that Agda said:)\n{said}"
                    && chars.get(i + 1) == Some(&'-')
                    && chars.get(i + 2).is_some_and(|c| is_space(*c))
                    && fs::create_dir_all(self.work.join("dumps")).is_ok()
                    && fs::write(&partial, &text).is_ok();
                    && let Some(msg) = v["message"].as_str()
                    (Some(name), None) => name.to_string(),
                    )
                    ))));
                    ))));
                    ))));
                    ))));
                    .and_then(|l| l.split('"').nth(1))
                    .and_then(|s| s.parse::<usize>().ok())
                    .chars()
                    .collect();
                    .collect::<Vec<_>>()
                    .collect::<Vec<_>>()
                    .collect::<Vec<_>>()
                    .find(|l| l.starts_with("(entry "))
                    .into_iter()
                    .iter()
                    .join(" "),
                    .join(" ");
                    .lines()
                    .lines()
                    .map(str::trim)
                    .map(|lib| lib.name.as_str())
                    .map(|n| {
                    .next()
                    .rev()
                    .rev()
                    .rev()
                    .split(|c: char| !c.is_ascii_digit())
                    .take(3)
                    .take(3000)
                    .unwrap_or_else(|| "before any record".to_string());
                    // (all the terms' imports are in the one module: where it does not load,
                    // none of the terms left can be evaluated, and each is told why)
                    ] {
                    _ => return Err(format!("its 'name:' field is not one name: {line:?}")),
                    attempt + 1
                    break;
                    continue;
                    continue;
                    crate::preview_line(&said, 300),
                    dropped = names.len() < before;
                    Err(why) => {
                    errors.push('\n');
                    errors.push_str(&error_message(&v["info"]));
                    for ext in [
                    format!(
                    format!("{prefix}.{n}")
                    Heard::Done(_) | Heard::Contents { .. } => {}
                    Heard::Done(kind) if kind == "NormalForm" => {
                    Heard::Ended => {
                    Heard::Failed(why) => break Outcome::Error(why),
                    Heard::Record(msg) => {
                    Heard::Silence => {
                    if !msg.ends_with('\n') {
                    if dropped {
                    if self.plain.len() > LAST_WORDS {
                    k + 1
                    k + 1
                    l.strip_prefix("(end ")?
                    let before = names.len();
                    let how = session.ended();
                    let tok = tok.trim_start_matches("M.");
                    match session.hear(cap) {
                    n
                    names.retain(|n| n != tok);
                    None => format!("ended by the system ({})", output.status),
                    Ok(s) => session = Some(s),
                    out.extend(names.into_iter().map(qualified));
                    out.push(std::mem::take(&mut path));
                    path.display()
                    pending.extend(modules.into_iter().map(qualified));
                    return Err(Box::new(AgdaError(format!(
                    return Err(Box::new(AgdaError(format!(
                    return Err(Box::new(AgdaError(format!(
                    return Err(Box::new(AgdaError(format!(
                    return Err(Box::new(AgdaError(format!("agda could not {to}: {why}"))));
                    return Err(format!("line {}: an indented line before any field", k + 1));
                    self.plain.push_back(line);
                    Some(c) => format!("exit status {c}"),
                    text.push_str(msg);
                    words.trim().to_string()
                    }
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
                "agda2antt: {module}: {} name(s) that two of its data types export are no seeds (they are reached through their types): {}",
                "cannot read the library file {}: {e}",
                "Cmd_show_module_contents_toplevel AsIs \"{}\"",
                "go seeds".to_string()
                "IOTCM \"{p}\" None Direct (Cmd_load \"{p}\" [])\nIOTCM \"{p}\" None Direct (Cmd_compute_toplevel IgnoreAbstract \"{walk}\")\n",
                "name: agda2antt-dump\ninclude: .\ndepend: {}\nflags: {}\n",
                && let Some(line) = all[pos + anchor.len()..]
                && let Some(pos) = all.find(&anchor)
                && line - first_seed_line < names.len()
                && line >= first_seed_line
                &file,
                &format!("Cmd_compute_toplevel IgnoreAbstract \"value {k} ({text})\""),
                ))));
                ));
                ));
                ));
                );
                );
                );
                .arg("--interaction-json")
                .arg("-v")
                .arg("agda2antt:10")
                .arg(format!("--library-file={}", libs.display()))
                .arg(NO_FORCING)
                .collect()
                .current_dir(&self.work)
                .filter_map(|v| at(v).as_str().map(str::to_string))
                .find(|(f, _)| f == field)
                .iter()
                .lines()
                .map(|(_, c)| c.as_slice())
                .map_while(Result::ok)
                .name,
                .spawn()?;
                .stderr(Stdio::piped())
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .unwrap()
                // (an Agda string inside the command's Haskell string: a module name has neither a
                // (one line first: the list of failed files at a run's end shows only that)
                // (the records that did arrive are kept beside the dumps, for whoever looks for
                // (Under --interaction-json Agda exits with status 0 after an error display.)
                // (what Agda said, in one line: which kind of name cannot be a seed is worth knowing,
                // (what an earlier, failed dump of this module left behind no longer says anything)
                // above all for 'dump --own', where a dropped seed's definition is in the dump only
                // How Agda ended, its own last words (its error displays and what it wrote to
                // if another definition of its file mentions it)
                // JSON hop is one more place a record could vanish (a malformed line is skipped)
                // out, a signal from the system and a type error look alike without these.
                // quote nor a backslash in it)
                // stderr: a heap that ran out says so there), and the last record that arrived.
                // the definition that was too much)
                // the macro's own count in '(end N)' must match the records that arrived: the
                // the walk does next: usually the first name that record mentions that is of
                // The walk prints a record when it has rendered it whole, so Agda was on what
                // this file and has no record yet (the walk is depth-first). A heap that ran
                chars[i] == '-'
                content.push(line.trim_start_matches(is_space).to_string());
                continue;
                continue;
                continue;
                continue;
                crate::preview_line(&shared.join(" "), 400)
                dropped = true;
                eprintln!(
                eprintln!(
                Err(format!("before it was asked, {}", session.ended()))
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => return Heard::Ended,
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => return Heard::Silence,
                Err(why) => {
                for own in ["Probe", "Dump", "Quote"] {
                format!("goOwn \\\"{module}.\\\" seeds")
                format!("{module}.{prefix}")
                fs::remove_file(&path).map_err(|e| {
                haskell_string(&full)
                Heard::Done(_) | Heard::Record(_) | Heard::Contents { .. } => {}
                Heard::Done(kind) if kind == "AllGoalsWarnings" => return Ok(session),
                Heard::Ended => {
                Heard::Failed(why) => {
                Heard::Silence => {
                if !line.starts_with('{') {
                if !path.is_empty() {
                if declared != Some(entries) {
                if let Some(tok) = after.split_whitespace().next() {
                if prefix.is_empty() {
                if tx.send(line).is_err() {
                if v["kind"] == "RunningInfo"
                let _ = fs::remove_file(self.work.join("dumps").join(format!("{module}.partial")));
                let after = &all[i + "Not in scope:".len()..];
                let declared = text.lines().find_map(|l| {
                let ended = match output.status.code() {
                let entries = text.lines().filter(|l| l.starts_with("(entry ")).count();
                let first = said.lines().next().unwrap_or("").to_string();
                let kept = records > 0
                let last = text
                let line = line.trim_start_matches("JSON> ");
                let mut words = line.split(is_space).filter(|w| !w.is_empty());
                let Ok(v) = serde_json::from_str::<serde_json::Value>(line) else {
                let partial = self.work.join("dumps").join(format!("{module}.partial"));
                let records = text.lines().filter(|l| l.starts_with("(entry ")).count();
                let said = if !words.trim().is_empty() {
                let said: String = all[pos..]
                let Some((_, content)) = fields.last_mut() else {
                let to = format!("load the sampler's module {}", file.display());
                let tok = names.remove(line - first_seed_line);
                let words: String = all
                loop {
                match (words.next(), words.next()) {
                match s.hear(cap) {
                match Session::start(self, &libs, &file, &to, load_cap) {
                module.to_string()
                modules: strings(&info["names"], |m| m),
                names: strings(&info["contents"], |c| &c["name"]),
                None => format!("Agda was ended by the system ({status})"),
                None => {}
                None if !line.trim_start_matches("JSON> ").starts_with('{') => {
                Ok((names, modules)) => {
                Ok(line) => line,
                out.push(Outcome::NotEvaluated(
                p = dump.display()
                path.display()
                return Err(
                return Err(Box::new(AgdaError(format!(
                return Err(format!(
                return Err(format!(
                return Err(format!("line {}: expected 'field:', found {line:?}", k + 1));
                return Ok(text);
                s.end();
                self.flags
                self.libraries
                session = None;
                shared.len(),
                Some(c) => format!("Agda ended with exit status {c}"),
                Some(heard) => return heard,
                vec![rest.to_string()]
                Vec::new()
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
                } else if output.status.code().is_none() {
                } else if v["kind"] == "DisplayInfo" && v["info"]["kind"] == "Error" {
                } else {
                } else {
                });
                })?;
                };
                };
                };
                };
            "  src\n",        // an indented line before any field
            "#!/bin/sh\necho started >> \"$(dirname \"$0\")/starts\"\nwhile IFS= read -r line; do\n{body}\ndone\n"
            "(Agda reported an error without a message)"
            "-- agda2antt, Agda side: render reflected definitions as S-expressions\n"
            "/t/lib$$HOME/a$$/x.agda-lib\n"
            ": x\n",          // no field name
            "agda could not show the contents of M.B: no such module"
            "agda could not show the contents of M: Agda ended with exit status 1: Error: no such option"
            "agda could not show the contents of M: while it loaded what that needs, Agda ended with exit status 251: agda: Heap exhausted;"
            "Agda2Antt.agda",
            "Agda2Antt.agda",
            "Cmd_load \"{}\" []",
            "dev"
            "Dump.agda",
            "Dump.agda",
            "Dump.agda",
            "include: .\n",   // no name: Agda allows it, the generated library cannot depend on it
            "IOTCM \"{}\" None Direct ({command})",
            "module Dump where\nopen import Agda2Antt\nopen import Agda.Builtin.Unit\n"
            "module Dump where\nopen import Probe\n"
            "module Probe where\n-- mine\n"
            "module Probe where\nimport A"
            "module Probe where\nimport A\n"
            "module Probe where\nimport A\ndata T : Set where\n"
            "module Probe where\nimport Cubical.Foundations.Prelude\n"
            "module Probe where\r\nimport A\r\n"
            "my name: x\n",   // a field's name is one word
            "name x\n",       // no colon
            "name: a b\n",    // two words
            "name: a\n  b\n", // two lines
            "name: cubical-0.9\ninclude: .\ndepend:\nflags: --safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness\n",
            "name: x\ninclude: a\ninclude: b\n", // a field given twice
            "Notes.agda",
            "Probe.agda",
            "Probe.agda",
            "Probe.agda",
            "Probe.agda",
            "Probe.agda",
            "Probe.agda",
            "Probe.agda",
            "{-# OPTIONS --cubical #-}\n-- agda2antt, Agda side: render reflected definitions\n"
            "{-# OPTIONS --cubical #-}\nmodule Dump where\nopen import Agda2Antt\nopen import Agda.Builtin.Unit\n"
            "{-# OPTIONS --cubical --guardedness -WnoUnsupportedIndexedMatch #-}\nmodule Probe where\nimport A\n"
            "{-# OPTIONS --cubical\n#-}\nmodule Probe where\nimport A\n"
            "{module}: Agda would not take {ATTEMPTS} of its exported names as seeds, one after another (the lines 'dropping seed' above say which and why): the dump of this module is given up"
            "{msg}\n(agda2antt runs Agda with --no-forcing, so Agda checks the library again and writes interface files beside it: give --library a writable copy of the library's sources)"
            &dump_lib,
            &probe,
            ("", "") => return format!("{how}, and said nothing"),
            ("", plain) => plain,
            (' ', _) => {
            ('\\', Some(' ')) | ('\\', Some('\\')) => path.push(chars.next().unwrap()),
            (c, _) => path.push(c),
            (of.as_array().into_iter().flatten())
            (written, _) => written,
            )
            ))
            ),
            );
            );
            );
            *count.entry(n.clone()).or_default() += 1;
            .and_then(|rest| rest.strip_suffix('\n'))
            .arg("--interaction-json")
            .arg("-v")
            .arg("agda2antt:10")
            .arg(&script)
            .arg(format!("--library-file={}", libs.display()))
            .arg(NO_FORCING)
            .args(["-c", r#"cat > "$0" && chmod 755 "$0""#])
            .collect();
            .collect();
            .collect();
            .collect();
            .current_dir(&agda.work)
            .filter(|(_, k)| **k > 1)
            .flat_map(|a| a.imports.iter().map(String::as_str))
            .flat_map(|line| include_paths(line))
            .is_err()
            .is_some_and(|module| !module.is_empty() && !module.contains(char::is_whitespace)),
            .iter()
            .iter()
            .iter()
            .iter()
            .libraries
            .lines()
            .map(|(n, _)| n.clone())
            .map(|lib| libraries_entry(&lib.file))
            .map(|p| dir.join(p))
            .module_contents("M")
            .module_contents("M")
            .next()
            .replace("\r\n", "\n")
            .replace(['\r', '\u{c}', '\u{85}', '\u{2028}', '\u{2029}'], "\n");
            .spawn()
            .spawn()?;
            .stderr(Stdio::from(fs::File::create(&stderr)?))
            .stdin(Stdio::piped())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .strip_prefix("module Probe where\nimport ")
            .to_string())
            .trim()
            .unwrap();
            .unwrap_err();
            .unwrap_err();
            .unwrap_or_default()
            .unwrap_or_default()
            // 'help') and 'opaque' definitions (Foundations.Structure's where-bound a') — unless
            // (a deprecated-but-valid seed), which must not be mistaken for the failing line.
            // (Agda may have ended since its last answer: the write then fails, and that is this
            // Agda's isAccessibleDef hides — the library's 'abstract' blocks (Homotopy.Hopf's
            // ambiguous name, a name that cannot be quoted): drop the seed on that line. (The
            // Any other error located at a line of the generated Dump module's seed list (an
            // are searched: the record stream also carries warning locations in Dump.agda
            // but this interaction command does (Agda 2.8.0 Interaction/BasicOps.hs
            // computeIgnoreAbstract; TypeChecking/Opacity.hs isAccessibleDef). The bodies are in
            // declaration: reflection's getDefinition answers 'postulate' for any definition
            // drop it and retry. Anything else is fatal. Only the error displays and stderr
            // IgnoreAbstract (Emacs's C-u C-c C-n), not by checking a 'run = go seeds'
            // JSON stream; errors as an Error display.
            // library may have a Dump.agda of its own: the prefix tells them apart.)
            // Scope errors name the offending identifier: "Not in scope:\n  M.foo at ..." —
            // term's outcome, not the run's)
            // the library's interface files (written under --no-forcing by the run that listed
            // The macro runs through the interaction protocol's Cmd_compute_toplevel under
            // the module's names, if they were not already), so this run checks Dump alone.
            // The records (debugPrint at -v agda2antt:10) arrive as RunningInfo messages in the
            // the type checker is in ignoreAbstractMode, which no reflection primitive can enter
            _ => return false,
            agda: script,
            AgdaError(format!(
            answers("M", "x", r#""A","B""#),
            answers("M.A", "w", r#""C""#),
            answers("M.A.C", "v", ""),
            answers("M.B", "y", r#""A""#),
            answers("M.B.A", "z", ""),
            assert!(parse(bad).is_err(), "{bad:?}");
            assert_eq!(hides_marks(&format!("--without-K  {flag}")), Some(flag));
            Box::new(AgdaError(format!("{}: {e}", path.display()))) as Box<dyn std::error::Error>
            child,
            child.stdin.take().unwrap().write_all(script.as_bytes())?;
            eprintln!(
            Err(e) => format!("Agda ended, and how could not be learned ({e})"),
            error_message(&neither),
            fields
            fields.push((field.to_string(), content));
            file: file.to_path_buf(),
            flags: String::new(),
            for dir in &lib.include {
            for line in raw.lines() {
            for line in std::io::BufReader::new(stdout)
            format!(
            format!("module {WORK_NS}.Probe where\nimport {module}\n"),
            fs::write(self.work.join(WORK_NS).join("Dump.agda"), src)?;
            haskell_string(&file.display().to_string())
            haskell_string(&file.display().to_string())
            Heard::Contents {
            Heard::Done(info["kind"].as_str().unwrap_or_default().to_string())
            Heard::Failed(error_message(info))
            hides_marks("--cubical --guardedness -WnoUnsupportedIndexedMatch"),
            hides_marks("--without-K --erasure --prop --two-level"),
            if !dropped
            if !dropped {
            if !seen.insert(full.clone()) {
            if errors.is_empty() && output.status.success() && text.contains("(end ") {
            if fields.iter().any(|(f, _)| f == field) {
            if fs::read_to_string(&path).is_ok_and(|text| former_driver_file(former, &text)) {
            if is_space(first) {
            if let Some(i) = all.find("Not in scope:") {
            if s.send(
            if session.is_none() {
            include,
            let (Some(field), None) = (words.next(), words.next()) else {
            let (src, first_seed_line) = dump_module(module, &names);
            let _ = writeln!(src, "import {m}");
            let all = format!("{errors}\n{}", String::from_utf8_lossy(&output.stderr));
            let anchor = format!("/{WORK_NS}/Dump.agda:");
            let answer = if session.send(&ask, &probe).is_err() {
            let ask = format!(
            let chars: Vec<char> = raw.chars().collect();
            let comment = (0..chars.len()).find(|&i| {
            let content = if rest.is_empty() {
            let dump = self.work.join(WORK_NS).join("Dump.agda");
            let full = if prefix.is_empty() {
            let how = session.ended();
            let left = deadline.saturating_duration_since(std::time::Instant::now());
            let line = line.trim_end_matches(is_space);
            let line = match self.lines.recv_timeout(left) {
            let line: String = chars[..comment.unwrap_or(chars.len())].iter().collect();
            let mut child = Command::new(&self.agda)
            let mut dropped = false;
            let mut errors = String::new();
            let mut text = String::new();
            let mut types = std::collections::HashMap::new();
            let mut value: Option<Result<String, String>> = None;
            let mut words = header.split(is_space).filter(|w| !w.is_empty());
            let outcome = loop {
            let output = child.wait_with_output()?;
            let path = self.work.join(former);
            let qualified = |n: String| {
            let raw = String::from_utf8_lossy(&output.stdout);
            let rest = rest.trim_start_matches(is_space);
            let s = session.as_mut().unwrap();
            let script = format!(
            let Some((header, rest)) = line.split_once(':') else {
            let Some(first) = line.chars().next() else {
            let text = haskell_string(&ask.agda);
            let walk = if self.own {
            lib.include,
            libraries: vec![],
            libraries_entry(Path::new("/t/lib$HOME/a$/x.agda-lib")),
            lines,
            LOADS.to_string(),
            match answer {
            match Heard::in_line(&line) {
            match session.hear(quiet) {
            matches!(Heard::in_line(done), Some(Heard::Done(kind)) if kind == "AllGoalsWarnings")
            matches!(Heard::in_line(unread), Some(Heard::Failed(why)) if why == "cannot read: IOTCM")
            name,
            None
            None
            None => {
            Ok(status) => match status.code() {
            out.push(outcome);
            own: false,
            panic!("not heard as a module's contents")
            parse("-- a development\nname: dev-- its name\n")
            parse("name: t\u{85}include: a\u{2029}").unwrap().include,
            paths(&["/d/a"])
            paths(&["/d/src", "/d/gen", "/abs", "/d/../base"])
            plain: Default::default(),
            r#"case "$line" in *'AsIs "{of}")')
            r#"{"kind":"Error","error":{"message":"/l/Forced.agda:6.1-17\n/l/_build: createDirectory:\npermission denied (Permission denied)"}}"#,
            r#"{"kind":"Error","error":{"message":"/w/Probe.agda:2.1-31\n/nix/store/x/_build/2.8.0/agda/Cubical/Core/Primitives.agdai:\nremoveLink: permission denied (Permission denied)"}}"#,
            r#"{"kind":"Error","error":{"message":"[InfectiveImport] Importing module A"},"warnings":[]}"#,
            r#"{"kind":"Error","error":{"message":"error: [LibraryError]\nLibrary 'base' not found."}}"#,
            return Err(Box::new(AgdaError(format!("agda could not {to}: {how}"))));
            return None;
            return Some(Heard::Failed(line.to_string()));
            return Some(Heard::Record(v["message"].as_str()?.to_string()));
            s.end();
            said.to_string(),
            said.to_string(),
            said.to_string(),
            self.stdin,
            serde_json::from_str(r#"{"kind":"Error","message":"Not in scope: M.x"}"#).unwrap();
            Some((first, after)) if first.ends_with("#-}") => after,
            Some([line]) => {
            Some(_) => return Err("its 'name:' field is not one name on one line".into()),
            std::collections::BTreeMap::new();
            stderr,
            stdin,
            use std::io::BufRead;
            work: dir.join("work"),
            {
            {
            {
            || msg.contains("Read-only file system"))
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else {
            } else {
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
        "Agda2Antt.agda" => text.starts_with("-- agda2antt, Agda side: "),
        "Dump.agda" => text.starts_with("module Dump where\nopen import Agda2Antt\n"),
        "module {WORK_NS}.Dump where\nopen import {WORK_NS}.Quote\nopen import Agda.Builtin.Unit\nopen import Agda.Builtin.List\nopen import Agda.Builtin.Reflection using (Name)\nimport {module} as M\n\nseeds : List Name\nseeds =\n"
        "Probe.agda" => text
        && (msg.to_lowercase().contains("permission denied")
        &self,
        )
        )
        )
        )
        )
        )
        )
        ))))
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
        .as_str()
        .collect::<String>()
        .join("\n");
        .map(|c| if c == '\n' || c == '\r' { ' ' } else { c })
        .or_else(|| info["message"].as_str())
        .replace('"', "\\\"")
        .replace('\\', "\\\\")
        .unwrap();
        .unwrap();
        .unwrap();
        .unwrap();
        .unwrap();
        .unwrap_or("(Agda reported an error without a message)");
        // 'flags:' line is the one place their flags are written
        // (beside the module, and named after it: whoever shares it shares the module too)
        // (each seed that Agda will not take costs one more run of Agda; the limit is there so that
        // (field, its content lines, each trimmed)
        // (how it ended stands on the first line: the list of failed files at a run's end shows only that)
        // (loading checks whatever the imports need checking: give it long)
        // (so Agda answers a command that it cannot read, and goes on to the next)
        // (the last submodule named is asked first, and its own submodules before its sisters)
        // A child process writes the script, so that this process never has it open for writing.
        // a library Agda cannot write into: an interface file it would replace, or the _build
        // a library Agda cannot write its interface files into
        // A name listed twice is one that two data types (or records) of the module export, a
        // a run cannot go on for ever, not because so many are expected)
        // a user's own module of that name, even one that begins alike
        // A work directory last used by an older agda2antt still has the driver's modules under
        // Agda looks the name up. Remove them if their text is what the driver wrote; any other
        // Agda refuses two modules of one name (AmbiguousTopLevelModuleName), whichever module
        // Agda's advice for a library that is not registered cannot be followed here
        // Agda's advice for this one is to edit the libraries file, which is written anew on
        // agda2antt is asked to dump; the driver's own are named so that no library should have
        // and the system starts no file that is open for writing ("Text file busy").
        // another kind is named; what is no answer is passed over
        // as written since the flags moved to the library file, and with the OPTIONS line before
        // directory it would make
        // Dump as written since the flags moved to the library file
        // every run
        // file of those names is the user's and stays.
        // first load also type-checks what has no interface file yet, hence the long limit.
        // flags are not read, and are not a comment either
        // no space after the dashes: not a comment, and so a second word
        // ONE Agda for the module and all its submodules: each start loads everything the module imports,
        // or make its _build directory (Agda 2.8.0's words on a read-only library without one)
        // other line ends, no final newline, a pragma that is not closed on its line
        // script open, the new process would hold that script open too until it ran its own program,
        // shared constructor name: 'quote M.c' is then ambiguous to Agda, every copy of it alike.
        // start goes, and each of these ends a line
        // Such a name is no seed; its data types are, and the walk reaches it through them.
        // the Agda side was never written into the work directory behind an OPTIONS line
        // the driver's modules all live in the work directory and so belong to this library: its
        // the driver's text under another file name
        // the one libraries file Agda reads (it replaces the user's own): a library that the
        // The tests run on several threads. If one of them started a process while another had its
        // their former top-level names, which clash with a library's own Probe or Dump once
        // them, but one that has is told so before Agda runs.
        // translated one depends on must be named with --library too
        // what Agda does to a text file before any parser sees it: one byte-order mark at the
        // which for a module with hundreds of files below it takes far longer than the answers. The
        ]
        ] {
        _ => false,
        Agda {
        agda: &Agda,
        AgdaLib::parse(text, Path::new("/d/lib.agda-lib"))
        asks: &[crate::sample::Ask],
        assert!(
        assert!(
        assert!(!former_driver_file(
        assert!(!former_driver_file(
        assert!(!former_driver_file(
        assert!(!former_driver_file(
        assert!(!former_driver_file(
        assert!(!former_driver_file(
        assert!(!former_driver_file(
        assert!(!former_driver_file(
        assert!(error_message(&missing).ends_with("with another --library)"));
        assert!(error_message(&no_build).ends_with("copy of the library's sources)"));
        assert!(error_message(&read_only).ends_with("copy of the library's sources)"));
        assert!(former_driver_file(
        assert!(former_driver_file(
        assert!(former_driver_file(
        assert!(former_driver_file(
        assert!(former_driver_file(
        assert!(Heard::in_line("JSON> ").is_none());
        assert!(Heard::in_line(r#"{"kind":"Status","status":{}}"#).is_none());
        assert!(lines.contains(&"import Lib.M as M"));
        assert!(parse("name: plain --\n").is_err());
        assert!(parse("name: plain --x\n").is_err());
        assert!(writer.wait().unwrap().success());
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
        assert_eq!(error_message(&new), "[InfectiveImport] Importing module A");
        assert_eq!(error_message(&old), "Not in scope: M.x");
        assert_eq!(lib.include, paths(&["/d/."]));
        assert_eq!(lib.include, paths(&["/d/my src", "/d/a\\b\tc"]));
        assert_eq!(lib.include, paths(&["/d/src", "/d/gen", "/d/more"]));
        assert_eq!(lib.name, "cubical-0.9");
        assert_eq!(lib.name, "dev");
        assert_eq!(lib.name, "t");
        assert_eq!(lines[first + 1], "  []");
        assert_eq!(lines[first - 1], "  (quote M.a) ∷");
        assert_eq!(lines[first], "  (quote M.R.f) ∷");
        assert_eq!(modules, ["R", "M"]);
        assert_eq!(names, ["f", "_∙_"]);
        assert_eq!(names, ["x", "B.y", "B.A.z", "A.w", "A.C.v"]);
        assert_eq!(parse("flags: --safe\nname: x\n").unwrap().name, "x");
        assert_eq!(parse("name: a--b -- c\n").unwrap().name, "a--b");
        assert_eq!(parse("name: x\n").unwrap().include, paths(&[]));
        assert_eq!(starts.lines().count(), 1, "Agda's starts");
        cap: std::time::Duration,
        const ATTEMPTS: usize = 24;
        drop(to_writer);
        Err(Box::new(AgdaError(format!(
        f.write_str(&self.0)
        file: &Path,
        for (k, ask) in asks.iter().enumerate() {
        for (k, raw) in text.split('\n').enumerate() {
        for attempt in 0..ATTEMPTS {
        for bad in [
        for flag in HIDES_MARKS {
        for former in ["Probe.agda", "Dump.agda", "Agda2Antt.agda"] {
        for lib in &self.libraries {
        for m in &imports {
        for n in &names {
        format!(
        format!(
        format!("{how}: {}", last.join("\n"))
        format!("{msg}\n(for agda2antt: name that library's .agda-lib file with another --library)")
        fs::create_dir_all(&dir).unwrap();
        fs::create_dir_all(&self.work)?;
        fs::create_dir_all(self.work.join(WORK_NS))?;
        fs::write(
        fs::write(
        fs::write(&file, src)?;
        fs::write(&libs, registered)?;
        fs::write(self.work.join(WORK_NS).join("Quote.agda"), AGDA_SIDE)?;
        if !shared.is_empty() {
        if let Some(mut s) = session {
        if line.starts_with("cannot read: ") || line.starts_with("not consumed: ") {
        if session.send(&load, file).is_err() {
        if v["kind"] != "DisplayInfo" {
        if v["kind"] == "RunningInfo" {
        let (src, first) = dump_module("Lib.M", &names);
        let (tx, lines) = std::sync::mpsc::channel();
        let _ = fs::remove_dir_all(&dir);
        let _ = self.child.kill();
        let _ = self.child.kill();
        let _ = self.child.wait();
        let _ = writeln!(src, "  (quote M.{n}) ∷");
        let agda = stand_in("once", &body);
        let body = [
        let body = [LOADS, &answers("M", "x", r#""A","B""#), refuses].join("\n");
        let body = [LOADS, later].join("\n");
        let cap = std::time::Duration::from_secs(3600);
        let content = |field: &str| {
        let deadline = std::time::Instant::now() + cap;
        let dies = "echo 'agda: Heap exhausted;' >&2; exit 251";
        let dir = file.parent().unwrap_or(Path::new("."));
        let dir = std::env::temp_dir().join(format!("agda2antt-{}-{test}", std::process::id()));
        let done = r#"{"kind":"DisplayInfo","info":{"kind":"AllGoalsWarnings"}}"#;
        let dump_lib = self.work.join("agda2antt-dump.agda-lib");
        let file = self.work.join(WORK_NS).join("Sample.agda");
        let how = match self.child.wait() {
        let imports: BTreeSet<&str> = asks
        let include = content("include")
        let info = &v["info"];
        let last = &lines[lines.len().saturating_sub(LAST_WORDS)..];
        let later = r#"case "$line" in *'AsIs "M")') echo 'Error: no such option'; exit 1;; esac"#;
        let lib = parse(
        let lib = parse("\u{feff}name: t\r\ninclude: src\r  gen\u{c}\tmore\u{2028}").unwrap();
        let lib = parse("name: x\ninclude: my\\ src a\\\\b\tc\n").unwrap();
        let lib = parse("name:\n  dev\ninclude: src\n  gen /abs\n\t../base\n").unwrap();
        let libs = self.libraries_file()?;
        let libs = self.libraries_file()?;
        let libs = self.libraries_file()?;
        let libs = self.work.join("libraries");
        let line = line.trim_start_matches("JSON> ");
        let line = r#"JSON> {"kind":"DisplayInfo","info":{"kind":"ModuleContents","contents":[{"name":"f","term":"ℕ"},{"name":"_∙_","term":"ℕ → ℕ"}],"names":["R","M"],"telescope":[]}}"#;
        let lines: Vec<&str> = src.lines().collect();
        let lines: Vec<&str> = words.lines().collect();
        let load = format!(
        let load_cap = std::time::Duration::from_secs(3600);
        let missing: serde_json::Value = serde_json::from_str(
        let mut child = Command::new(&agda.agda)
        let mut count: std::collections::BTreeMap<String, usize> =
        let mut fields: Vec<(String, Vec<String>)> = Vec::new();
        let mut names: Vec<String> = names.to_vec();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut pending = vec![String::new()];
        let mut registered: String = self
        let mut seen = BTreeSet::new();
        let mut session = Session {
        let mut session = Session::start(self, &libs, &probe, &to, cap)?;
        let mut session: Option<Session> = None;
        let mut src = format!("module {WORK_NS}.Sample where\nopen import {WORK_NS}.Quote\n");
        let mut to_writer = writer.stdin.take().unwrap();
        let mut writer = Command::new("sh")
        let name = match content("name") {
        let names = ["a".to_string(), "R.f".to_string()];
        let names = agda.module_contents("M").unwrap();
        let neither: serde_json::Value = serde_json::from_str(r#"{"kind":"Error"}"#).unwrap();
        let new: serde_json::Value = serde_json::from_str(
        let no_build: serde_json::Value = serde_json::from_str(
        let old: serde_json::Value =
        let out = Command::new(&self.agda).arg("--version").output()?;
        let plain = Vec::from(std::mem::take(&mut self.plain)).join("\n");
        let probe = self.work.join(WORK_NS).join("Probe.agda");
        let read_only: serde_json::Value = serde_json::from_str(
        let refuses = r#"case "$line" in *'AsIs "M.B")')
        let said = stand_in("dies-asked", &body)
        let said = stand_in("dies-loading", dies)
        let said = stand_in("refused", &body).module_contents("M").unwrap_err();
        let script = dir.join("agda");
        let shared: Vec<String> = count
        let Some(Heard::Contents { names, modules }) = Heard::in_line(line) else {
        let starts = fs::read_to_string(agda.agda.with_file_name("starts")).unwrap();
        let stderr = file.with_extension("stderr.txt");
        let stdin = child.stdin.take().unwrap();
        let stdout = child.stdout.take().unwrap();
        let strings = |of: &serde_json::Value, at: fn(&serde_json::Value) -> &serde_json::Value| {
        let text = format!(
        let text = fs::read_to_string(path).map_err(|e| {
        let text = text
        let text = text.strip_prefix('\u{feff}').unwrap_or(text);
        let to = format!("show the contents of {module}");
        let unread = "JSON> cannot read: IOTCM";
        let v = serde_json::from_str::<serde_json::Value>(line).ok()?;
        let words = match (written.trim(), plain.trim()) {
        let written = fs::read_to_string(&self.stderr).unwrap_or_default();
        libs: &Path,
        loop {
        loop {
        match (c, chars.peek()) {
        match text.split_once('\n') {
        modules: Vec<String>,
        msg.to_string()
        names.retain(|n| count[n] == 1);
        names: Vec<String>,
        Ok(())
        Ok(AgdaLib {
        Ok(libs)
        Ok(out)
        Ok(out)
        Ok(String::from_utf8_lossy(&out.stdout)
        out.push(path);
        ps.iter().map(PathBuf::from).collect()
        quiet: std::time::Duration,
        registered.push_str(&libraries_entry(&dump_lib));
        self.end();
        self.stdin.flush()?;
        Self::parse(&text, path).map_err(|e| {
        Some(if info["kind"] == "Error" {
        std::thread::spawn(move || {
        text
        to: &str,
        to_writer.write_all(text.as_bytes()).unwrap();
        use crate::sample::Outcome;
        while let Some(prefix) = pending.pop() {
        writeln!(
        || (c > '\u{ff}' && c.is_whitespace() && !matches!(c, '\u{2028}' | '\u{2029}'))
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if info["kind"] == "ModuleContents" {
        } else {
        })
        })
        })
        });
        })?;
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
    (flags.split_whitespace()).find_map(|word| HIDES_MARKS.iter().find(|f| **f == word).copied())
    (src, first_seed_line)
    ) -> R<Session> {
    ) -> R<Vec<crate::sample::Outcome>> {
    );
    // (each seed in parentheses: without them Agda cannot parse a list that has operator names
    // in it, 'quote M._+_ ∷ quote M._-_ ∷ …' is AmbiguousParseForApplication to it, and it
    // reports that at the list's first line, not at the operator's)
    /// "Checking …" line starts the time anew.
    /// 'depend:' line needs.
    /// 'dump --own': a dump holds the root file's own definitions only (Agda2Antt.agda 'goOwn')
    /// (the '(entry ...)' lines, '(begin)' and '(end N)'). Names Agda cannot resolve in the
    /// (what it wrote to its standard error, or else its last plain line). A heap that ran out, a signal
    /// a DisplayInfo Error, with Agda's message
    /// a DisplayInfo ModuleContents: the names that the module exports, and its submodules
    /// a DisplayInfo of any kind but ModuleContents and Error: the kind's name (NormalForm,
    /// a RunningInfo message (the driver's records arrive so)
    /// A stand-in for Agda: a shell script that notes each start in the file 'starts' beside it, and
    /// Agda is given; and clears the work directory of an older agda2antt's own modules.
    /// Agda's output ended: the process is gone (out of memory, a crash)
    /// AllGoalsWarnings)
    /// are in one module, and where that module does not load, this term and every one after it
    /// command cannot be interrupted.
    /// contents of its named submodules (record modules, 'module M where') qualified by the
    /// does (Agda.Utils.IO.UTF8.readTextFile, then Agda.Interaction.Library.Parse) and refuses
    /// driver's Agda module), evaluated one at a time through the interaction protocol under
    /// dump module's scope (e.g. not actually exported) are dropped and the run retried.
    /// every library that a root module, or anything it imports, belongs to (Agda's built-in
    /// from the system and an option that Agda refuses look alike without these.
    /// Generate Dump.agda quoting 'names' of 'module' and run it; returns the record stream
    /// How Agda ended, once its output has: its exit status or the system's signal, and its last words
    /// IgnoreAbstract, as the dumps are made (Cmd_compute_toplevel, the command 'agda2antt dump'
    /// is an error. A term that gets no answer within 'cap', during which Agda ends, or before
    /// library aside)
    /// not one line of interest within the time allowed
    /// reaches them through the bodies that use them.
    /// Reads 'name:' and 'include:' from the text of the .agda-lib file 'file' as Agda 2.8.0
    /// scratch directory for generated modules, library files and Agda's _build
    /// Starts Agda and loads 'file'. 'to' says in an error what the session was for: "agda could not
    /// submodule path. Anonymous-module and where-block definitions are not listed; the walk
    /// the agda executable
    /// the directories its modules are found under, resolved against the file's own directory
    /// the flags the driver's own modules are checked under (README.md, "Commands")
    /// the last lines of Agda's output that were no JSON (an option that it refuses is told so)
    /// The names a module exports, as Agda's scope sees them (re-exports included), with the
    /// The normal form of each of 'asks', by reflection's 'normalise' (the macro 'value' of the
    /// The stand-in's answer to a load, and to a question about the module 'of'.
    /// then runs 'body' with each line of its input in $line. Returns the driver over it.
    /// uses). A term that Agda refuses is an error of that term alone; but every term's imports
    /// What 'agda --version' prints first.
    /// what Agda refuses. Unlike Agda it requires 'name:', which the generated library's
    /// What one line of Agda's output says, if it is of interest.
    /// where Agda's standard error goes: a heap that ran out says so there
    /// which Agda had ended, is not evaluated: Agda is started again for the next one, since a
    /// Writes the work directory's library file, the driver's Agda side and the libraries file
    /// {to}: …". The load is given up when Agda has printed nothing of interest for 'quiet': each
    child: std::process::Child,
    const LOADS: &str = r#"case "$line" in *Cmd_load*)
    Contents {
    Done(String),
    Ended,
    Failed(String),
    fn a_byte_order_mark_goes_and_agda_s_six_line_ends_end_lines() {
    fn a_comment_is_two_dashes_followed_by_a_space_wherever_they_stand() {
    fn a_dollar_sign_is_doubled_in_the_libraries_file() {
    fn a_field_continues_on_indented_lines_and_an_absolute_path_stays() {
    fn a_module_s_contents_are_heard_as_its_names_and_its_submodules() {
    fn a_submodule_that_agda_cannot_show_is_named_with_agda_s_words() {
    fn agda_is_started_once_for_a_module_and_all_its_submodules() {
    fn agda_s_error_message_is_found_in_both_shapes_of_the_protocol() {
    fn answers(of: &str, name: &str, modules: &str) -> String {
    fn drop(&mut self) {
    fn end(&mut self) {
    fn ended(&mut self) -> String {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn hear(&mut self, cap: std::time::Duration) -> Heard {
    fn how_agda_ended_is_said_with_its_last_words() {
    fn in_line(line: &str) -> Option<Heard> {
    fn include_paths_split_at_spaces_with_agda_s_two_escapes() {
    fn libraries_file(&self) -> R<PathBuf> {
    fn no_include_field_means_no_directory_as_for_agda() {
    fn only_an_older_driver_s_own_files_are_recognized() {
    fn parse(text: &str) -> Result<AgdaLib, String> {
    fn parse(text: &str, file: &Path) -> Result<AgdaLib, String> {
    fn paths(ps: &[&str]) -> Vec<PathBuf> {
    fn reads_name_and_include_from_the_cubical_library_s_file() {
    fn send(&mut self, command: &str, file: &Path) -> R<()> {
    fn stand_in(test: &str, body: &str) -> Agda {
    fn start(
    fn the_first_seed_s_line_is_counted_from_the_generated_module() {
    fn the_flags_that_hide_marks_are_known() {
    fn what_agda_refuses_is_refused_and_a_missing_name_too() {
    for n in names {
    format!("Agda printed nothing for {} s", quiet.as_secs())
    format!("{}\n", path.display().to_string().replace('$', "$$"))
    if !path.is_empty() {
    if msg.contains("[LibraryError]") && msg.contains("not found") {
    let first_seed_line = src.lines().count() + 1;
    let msg = info["error"]["message"]
    let mut chars = line.chars().peekable();
    let mut out = Vec::new();
    let mut path = String::new();
    let mut src = format!(
    let text = if file != "Agda2Antt.agda" && text.starts_with("{-# OPTIONS ") {
    lines: std::sync::mpsc::Receiver<String>,
    match file {
    matches!(c, ' ' | '\t'..='\r' | '\u{a0}')
    out
    plain: std::collections::VecDeque<String>,
    pub agda: PathBuf,
    pub file: PathBuf,
    pub flags: String,
    pub fn dump(&self, module: &str, names: &[String]) -> R<String> {
    pub fn module_contents(&self, module: &str) -> R<Vec<String>> {
    pub fn read(path: &Path) -> R<AgdaLib> {
    pub fn sample(
    pub fn version(&self) -> R<String> {
    pub include: Vec<PathBuf>,
    pub libraries: Vec<AgdaLib>,
    pub name: String,
    pub own: bool,
    pub work: PathBuf,
    Record(String),
    Silence,
    src.push_str("  []\n");
    stderr: PathBuf,
    stdin: std::process::ChildStdin,
    text.chars()
    use super::*;
    use super::former_driver_file;
    while let Some(c) = chars.next() {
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
    } else if (msg.contains(".agdai") || msg.contains("_build"))
    } else {
    } else {
    },
    };
  echo 'JSON> {"kind":"DisplayInfo","info":{"kind":"AllGoalsWarnings"}}'
  echo 'JSON> {{"kind":"Status","status":{{}}}}'
  echo '{"kind":"DisplayInfo","info":{"kind":"Error","error":{"message":"no such module"}}}';; esac"#;
  echo '{"kind":"InteractionPoints","interactionPoints":[]}';; esac"#;
  echo '{"kind":"RunningInfo","message":"Checking M"}'
  echo '{{"kind":"DisplayInfo","info":{{"kind":"ModuleContents","contents":[{{"name":"{name}","term":"T"}}],"names":[{modules}],"telescope":[]}}}}';; esac"#
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Debug)]
// Modified by Anthropic, 2026-12-15
//! Driving Agda: list a module's exported names through the --interaction-json protocol,
//! generate the Dump module that quotes them, run it, and keep the record stream.
/// 'text' as it stands inside a Haskell string literal, which is what the interaction protocol
/// (Rust neither ends nor awaits a child process that is dropped.)
/// A library's .agda-lib file and what the driver reads from it.
/// a module that imports the cubical library needs.
/// a module that sets it, so a library that uses one can be dumped only with it in --agda-flags.
/// A running 'agda --interaction-json' with one of the modules that the driver writes loaded (Probe,
/// Agda error located at a seed's line names the seed to drop.
/// Agda's message in an Error display of the --interaction-json protocol:
/// and two backslashes are one (Agda's parsePaths).
/// at a dollar sign there and reads a doubled one as a dollar sign.
/// differs on U+0085, U+2028 and U+2029, which never get here: they have ended a line).
/// Dump module that imports it, so that both get the flags given with --agda-flags.
/// flags line or an OPTIONS pragma of the generated modules does not. The library must then lie
/// forced where a data type is CHECKED, so the flag must reach the library's own modules, which a
/// GHC's isSpace, which Agda's reader of .agda-lib files uses (Rust's char::is_whitespace
/// Given on Agda's command line in every run: Agda decides which constructor arguments are
/// How many lines of what Agda last said are shown when it has ended.
/// into the work directory, which is on Agda's include path, under this prefix: a name that no
/// Is 'text' what an older agda2antt wrote into the work directory under the name 'file'? Probe:
/// its header and one import, nothing else; Dump: its header and the import of the driver's Agda
/// library is expected to use.
/// no dump has it: cohesion ('@♭'; --flat-split turns --cohesion on), polarity ('@++') and the
/// pragma, which the driver wrote before the flags moved to the library file.
/// reads its arguments as: a backslash and a double quote escaped, a line break as a space.
/// reads its output.
/// Sample): commands go in one at a time, and the answers come back line by line from a thread that
/// side; Agda2Antt: the Agda side's own first line. Probe and Dump may follow a one-line OPTIONS
/// The Agda side (agda/Agda2Antt.agda), written into the work directory on every run, beside the
/// The driver writes its own modules (Probe, Dump, and Quote, the copy of agda/Agda2Antt.agda)
/// The Dump module for 'module', quoting 'names', and the line its first seed stands on: an
/// The first of HIDES_MARKS among the words of 'flags'. (Agda 2.8.0 takes no flag cut short.)
/// The flags the generated Agda modules are checked under when --agda-flags is not given: what
/// The flags under which Agda takes a mark on a binder that its reflection does not show, so that
/// The line for 'path' in the libraries file Agda is handed. Agda expands an environment variable
/// The paths of one 'include:' line: split at spaces; backslash-space is a space inside a path
/// ticks of guarded type theory ('@tick'). Agda wants each of them set by every module that imports
/// under the display's "info".
/// What is said of a [`Heard::Silence`].
/// What the next line of interest in a session's output says.
/// where Agda can write its interface files. Why, and what it costs: README.md, "Commands".
/// {"kind":"Error","error":{"message":…}} in Agda 2.8.0; older versions put the message directly
const AGDA_SIDE: &str = include_str!("../agda/Agda2Antt.agda");
const HIDES_MARKS: [&str; 4] = ["--cohesion", "--flat-split", "--polarity", "--guarded"];
const LAST_WORDS: usize = 20;
const NO_FORCING: &str = "--no-forcing";
const WORK_NS: &str = "Agda2anttWork";
enum Heard {
fn dump_module(module: &str, names: &[String]) -> (String, usize) {
fn error_message(info: &serde_json::Value) -> String {
fn former_driver_file(file: &str, text: &str) -> bool {
fn haskell_string(text: &str) -> String {
fn include_paths(line: &str) -> Vec<String> {
fn is_space(c: char) -> bool {
fn libraries_entry(path: &Path) -> String {
fn silent_for(quiet: std::time::Duration) -> String {
impl Agda {
impl Agda {
impl AgdaLib {
impl Drop for Session {
impl Heard {
impl Session {
impl std::error::Error for AgdaError {}
impl std::fmt::Display for AgdaError {
mod former_driver_file_tests {
mod tests {
pub const CUBICAL_FLAGS: &str = "--cubical --guardedness -WnoUnsupportedIndexedMatch";
pub fn hides_marks(flags: &str) -> Option<&'static str> {
pub struct Agda {
pub struct AgdaError(pub String);
pub struct AgdaLib {
struct Session {
type R<T> = Result<T, Box<dyn std::error::Error>>;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
