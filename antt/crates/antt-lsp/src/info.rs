






















































                        files.place_of(self.home(&n.site)),
                        n.span,
                        self.position(&n.site),
                        |((s, e), r)| json!({"start": pos_json(s), "end": pos_json(e), "message": r.message}),
                    ""
                    ", passed on unfoldable"
                    "declared:    "
                    && d.kind != "CoveredName"
                    && d.kind != "DependsOnUnadmitted"
                    && d.kind != "UnusedUse"
                    && shown < ELSEWHERE;
                    (
                    )
                    )
                    .collect();
                    .collect::<Vec<_>>()
                    .entry(*name)
                    .get(t.span.start as usize..t.span.end as usize)
                    .into();
                    .map(
                    .map(|(site, home)| site_json(site, home))
                    .or_insert_with(|| (self.line_col)(text));
                    .to_owned();
                    .unwrap_or("")
                    continue;
                    false => format!("defined at {}", sites.join(", ")),
                    false => out += &format!("  {label}{line}\n"),
                    out += "no term that was elaborated holds this stretch\n";
                    out += &format!("{} {}\n", kind_name(t.kind), first_line(s));
                    true => "which has no place".to_owned(),
                    true => out += &format!("  {:1$}{line}\n", "", label.len()),
                "  (elsewhere in the file: {faults} more errors or warnings, {others} goals or notes; antt check --allow-holes {} lists the errors, antt report everything)\n",
                "end": pos_json(e),
                "kind": d.kind,
                "kind": kind_name(t.kind),
                "message": d.message,
                "severity": severity_name(d.severity),
                "span": [t.span.start, t.span.end],
                "start": pos_json(s),
                "text": s,
                "{}:   in `{}` of module `{}` ({}): {}\n",
                "{}: internal checks of the tool failed while this file was analyzed, {} time(s), and the analysis went on: some of its answers may be missing. That is a bug in the tool, not a mistake in your source. Please report the lines below, with the file, to the tool's owners.\n",
                &a.definition(off),
                &mut files,
                (n.sites.iter().map(|d| (self.site(d), self.home(d).kept()))).collect()
                (None, None) => out += "no token here\n",
                (None, None) if place.of_a_stretch => {
                (None, Some((_, s))) => out += &format!("the term {}\n", first_line(s)),
                (Some((t, s)), _) => {
                (t, s)
                .collect()
                .collect(),
                .collect();
                .filter_map(|(path, text)| Some((path.as_str(), line_col(text.as_ref()?))))
                .map(|n| {
                .map(|r| (lc(r.span.start), lc(r.span.end)))
                // (A declaration not checked because another was not admitted is a consequence. A warning on a leaf of a `use` line stands at the
                // byte offsets into the file, half-open
                // top of the file, and would take the places of what bears on the position.)
                [a.brings(off).as_deref(), a.joins(off).as_deref()],
                [rows(&h.declared_names), rows(&h.instantiated_names)]
                _ => "type:        ",
                a.hover(off),
                a.made_from(off).as_ref(),
                faults += usize::from(fault && !told);
                format!("`{first}{more}`")
                format!("{item}, in the built module {module}")
                if !told {
                if *unfoldable {
                j["related"] = (places.iter().zip(&d.related))
                kind_name(*kind),
                let comma = if k > 0 { "," } else { "" };
                let definitions: Value = (sites.iter())
                let first = s.lines().next().unwrap_or("");
                let lc = built_in
                let more = if first.len() < s.len() { "…" } else { "" };
                let mut built_in = self.built_in.borrow_mut();
                let row = json!({"name": name, "kind": kind_name(*kind), "definitions": definitions, "unfoldable": unfoldable});
                let s = (self.text)
                let told = fault
                match line.starts_with(' ') {
                match sites.is_empty() {
                None => format!("{}:{l}:{c}: ", self.path),
                off,
                others += usize::from(!fault);
                out += &format!("  at this use: {i}\n");
                out += &format!("  context:     {line}\n");
                out.write_all(b",")?;
                self.caught.len()
                self.path
                self.path,
                self.path, c.declaration, c.module, c.during, c.what
                self.there.get(path.as_str()).map(|lc| within(&**lc, span))
                shown += usize::from(told);
                Some(((to_l, to_c), _)) => format!("{}:{l}:{c}-{to_l}:{to_c}: ", self.path),
                Some((t, _)) if matches!(t.kind, TokenKind::Ruleset | TokenKind::Module) => {
                Some(token),
                Some(within(&**lc, span))
                write!(out, "{comma}{}", keys_sorted(row))?;
                }
                }
                }
                }
                }
                } else {
                })
                },
                },
            ",\"cut\":{{\"declared\":{},\"instantiated\":{}}},\"names\":{{\"declared\":",
            "],\"files\":{},\"files_in\":{},\"diagnostics\":{},\"refused\":{},\"caught\":{}}}",
            "{{\"at\":{},\"span\":[{},{}]",
            "{{\"line\":{},\"column\":{},\"token\":{},\"definitions\":{definitions},",
            "{{\"version\":{VERSION},\"file\":{},\"tokens\":[",
            ("built", Some(module)) => Home::Built(module),
            ("context", h.context.as_ref()),
            ("declared", Some(&h.declared)),
            ("doc", h.doc.as_ref()),
            ("file", None) => Home::File(file),
            ("instantiated", h.instantiated.as_ref()),
            ("prelude", Some(name)) => Home::Prelude(name),
            ((_, None, None), Home::Built(module)) => format!("the built module {module}"),
            ((_, None, Some(item)), Home::Built(module)) => {
            ((p, None, _), _) => format!("{p} (position unavailable)"),
            ((p, Some(((l, c), _)), _), _) => format!("{p}:{l}:{c}"),
            (lc(d.span.start), lc(d.span.end), d, places)
            (names.iter())
            (placer.here)(about.end as usize),
            (placer.place(
            (start, (end.0 == start.0).then_some(end.1))
            ))
            );
            );
            );
            );
            .collect();
            .map(|(site, home)| site_json(site, home))
            .write_json(out)?;
            // (a set of lemmas and a module have no type: hover shows a line as written)
            // (of a stretch: the term's own stretch, in the form in which it can be asked again)
            // (One line per candidate while an overloaded name is not disambiguated. A goal that is laid out by shape has further lines, which are set
            // (there is no file to count lines in)
            // a text's first line only, so that every item stays on one line
            // in: they stand under its first.)
            // the places the message speaks of, in this file: absent when there are none
            _ => None,
            _ => None,
            _ => return None,
            brings,
            built_in: Default::default(),
            cut(h.declared_cut),
            cut(h.instantiated_cut)
            definitions: definitions.iter().map(|d| self.site(d)).collect(),
            DefSite::Built { .. } => None,
            DefSite::Built { module, .. } => Home::Built(module),
            DefSite::Built { name, .. } => name.clone(),
            DefSite::BuiltIn { name, .. } => Home::Prelude(name),
            DefSite::BuiltIn { name, text, span } => {
            DefSite::OtherFile { path, .. } => Home::File(path),
            DefSite::OtherFile { path, .. } => Some(path.clone()),
            DefSite::OtherFile { path, .. } => Some(path.clone()),
            DefSite::OtherFile { path, span } => {
            DefSite::ThisFile(_) => Home::File(self.path),
            DefSite::ThisFile(_) | DefSite::OtherFile { .. } | DefSite::BuiltIn { .. } => None,
            DefSite::ThisFile(s) => Some(within(&*self.here, s)),
            for (k, (name, kind, sites, unfoldable)) in names.iter().enumerate() {
            for line in declared.lines() {
            for line in h.context.iter().flat_map(|cx| cx.lines()) {
            h.span.end
            h.span.start,
            here: line_col(text),
            Home::Built(module) => (&mut self.at[2], module),
            Home::Built(module) => format!("built:{module}").into(),
            Home::Built(module) => Home::Built(module),
            Home::Built(module) => Home::Built(module.to_owned()),
            Home::Built(module) => json!({"in": "built", "name": module}),
            Home::File(_) => json!({"in": "file"}),
            Home::File(path) => (&mut self.at[0], path),
            Home::File(path) => Home::File(path),
            Home::File(path) => Home::File(path.to_owned()),
            Home::File(path) => path.into(),
            Home::Prelude(name) => (&mut self.at[1], name),
            Home::Prelude(name) => format!("prelude:{name}").into(),
            Home::Prelude(name) => Home::Prelude(name),
            Home::Prelude(name) => Home::Prelude(name.to_owned()),
            Home::Prelude(name) => json!({"in": "prelude", "name": name}),
            homes: definitions.iter().map(|d| self.home(d).kept()).collect(),
            hover: hover.map(|h| ((self.here)(h.span.start as usize), h)),
            if !here(start, end) {
            if !places.is_empty() {
            if k > 0 {
            if let Some(i) = &instantiated {
            j
            joins,
            json!(a.refused()),
            json!(files.listed),
            json!(path)
            json!({
            keys_sorted(caught_json(&a.caught())),
            keys_sorted(diagnostics_json(&diagnostics(a, text, line_col))),
            keys_sorted(homes_json(&files.homes)),
            keys_sorted(json!(token)),
            let (declared, instantiated) = h.shown();
            let (mark, kind, sites) = (
            let (start, end) = (lc(s.start as usize), lc(s.end as usize));
            let fault = d.severity != Severity::Information;
            let first_line = |s: &str| {
            let label = match &place.token {
            let mut j = json!({
            let off = token.span.start;
            let places = (d.related.iter())
            let row = |n: &antt_ide::Brought| (n.name.clone(), n.kind, sites(n), n.unfoldable);
            let sites = |n: &antt_ide::Brought| {
            let sites: Vec<String> = sites.iter().map(|(site, home)| at(site, home)).collect();
            let Some(names) = names else { continue };
            line_col,
            made_from: made_from.map(|d| (self.site(d), self.home(d).kept())),
            match (&place.token, &place.term) {
            names.map(|names| names.iter().map(row).collect())
            names: hover.as_ref().map_or_else(Default::default, |h| {
            None => out.write_all(b"null,null,null]")?,
            of_a_stretch: false,
            out += "  brings:      nothing\n";
            out += &format!(
            out += &format!(
            out += &format!(
            out += &format!("  defined at:  {}\n", at(site, home));
            out += &format!("  {label:12} {kind} `{name}`, {sites}{mark}\n");
            out += &format!("{}:{l}:{c}: {}: {}\n", self.path, d.kind, d.message);
            out += &match &place.term {
            out,
            out,
            out,
            out,
            out,
            out.write_all(b"],")?;
            path,
            pos: (self.here)(off as usize),
            pos_json(p),
            return out.write_all(b"null}");
            return place;
            self.home(d).file().into_owned(),
            self.pos.0,
            self.pos.1,
            self.position(d),
            Self::item(d),
            serde_json::to_writer(&mut *out, &text)?;
            Some(((line, column), None)) => write!(out, "{line},{column},null]")?,
            Some(((line, column), Some(end))) => write!(out, "{line},{column},{end}]")?,
            term.unwrap_or("").to_owned(),
            term: None,
            text,
            there: (others.iter())
            token: token.map(|t| {
            write!(out, ",\"{key}\":")?;
            write!(out, "\"made_from\":{},", site_json(site, home))?;
            write!(out, "\"term_ends\":{},", pos_json(end))?;
            write!(out, "\"{key}\":[")?;
            }
            }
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
            }),
            }),
            });
            };
            };
            };
            };
        &definitions,
        &definitions,
        &from_disk,
        &from_disk,
        &mut files,
        &mut files,
        &self,
        (
        (
        (definitions.iter().chain(in_the_hover)).filter_map(|d| match d {
        (home.file() == file).then_some(home)
        (self.place.write_json(&mut written)).expect("a vector takes every write");
        )
        )
        )
        )?;
        )?;
        )?;
        )?;
        .collect()
        .collect()
        .collect::<Vec<_>>()
        .find(|severity| severity_name(*severity) == word)
        .find(|t| t.span.start <= off && off < t.span.end.max(t.span.start + 1));
        .flat_map(|h| h.declared_names.iter().chain(&h.instantiated_names))
        .flat_map(|h| h.declared_names.iter().chain(&h.instantiated_names))
        .into()
        .map(|(s, e, d, places)| {
        .map(|c| json!({"module": c.module, "declaration": c.declaration, "during": c.during, "what": c.what}))
        .map(|d| {
        .map(|name| &name.site);
        .map(|name| &name.site);
        // (a file that was not analyzed has no token to speak of, not even "none here")
        // (a glob: a line for each name, with every place that the name leads to)
        // (the key stands only at a declaration that is said to be made from something)
        // (the key stands only in an answer about a chosen stretch)
        // (the keys stand only at a glob that was read)
        // (whatever else is said: a check of the front end's own failed)
        // has a hundred goals; `antt check --allow-holes` lists them.
        // warnings, since they bear on what is said above, and the counts. A file of erased proofs
        // What stands at the position asked about, whole. Of the rest: the first few errors and
        [brings.as_deref(), joins.as_deref()],
        [None, None],
        ] {
        about.start,
        at.insert(name.to_owned(), self.listed.len());
        Binder => "binder",
        caught: a.caught(),
        caught: a.caught(),
        Cofibration => "cofibration",
        Comment => "comment",
        const ELSEWHERE: usize = 3;
        Constructor => "constructor",
        Cut::Answer => "answer",
        Cut::Caller => "caller",
        Cut::Display => "display",
        Cut::Type => "type",
        DataType => "data-type",
        Definition => "definition",
        definitions: &[DefSite],
        diagnostics: diagnostics(&*a, text, line_col),
        diagnostics: diagnostics(&*a, text, line_col),
        Dimension => "dimension",
        Field => "field",
        files: &mut Files,
        files: files.listed,
        files: files.listed,
        for (k, token) in a.tokens().into_iter().enumerate() {
        for (key, names) in [("brings", &self.brings), ("joins", &self.joins)] {
        for (key, text) in [
        for (label, (name, kind, sites, unfoldable)) in brings.chain(joins) {
        for (site, home) in place.definitions.iter().zip(&place.homes) {
        for (start @ (l, c), end, d, _) in &self.diagnostics {
        for c in &self.caught {
        Hole => "hole",
        homes: files.homes,
        homes: files.homes,
        hover,
        hover,
        hover: Option<Hover>,
        if !self.caught.is_empty() {
        if faults + others > 0 {
        if let Some(&place) = at.get(name) {
        if let Some((_, h)) = &place.hover {
        if let Some((end, _)) = &self.term {
        if let Some((site, home)) = &self.made_from {
        if place.brings.as_ref().is_some_and(|names| names.is_empty()) {
        if self.refused.is_none() {
        j
        j["caught"] = caught_json(&self.caught);
        j["diagnostics"] = diagnostics_json(&self.diagnostics);
        j["file"] = json!(self.path);
        j["files"] = json!(self.files);
        j["files_in"] = homes_json(&self.homes);
        j["refused"] = json!(self.refused.as_ref().map(|r| &r.why));
        j["version"] = json!(VERSION);
        Keyword => "keyword",
        let (at, name) = match home {
        let (l, c) = place.pos;
        let (mut shown, mut faults, mut others) = (0usize, 0usize, 0usize);
        let [brings, joins]: [Option<Vec<BroughtRow>>; 2] = of_a_glob.map(|names| {
        let at = |site: &Site, home: &Home| match (site, home) {
        let brings = place.brings.iter().flatten().map(|row| ("brings:", row));
        let comma = if k > 0 { "," } else { "" };
        let cut = |by: Option<Cut>| json!(by.map(cut_name));
        let definitions: Value = (self.definitions.iter().zip(&self.homes))
        let here = |start: &Pos, end: &Pos| *start <= place.pos && place.pos <= *end;
        let home = match (within, name) {
        let joins = (place.joins.iter().flatten()).map(|row| ("joins leaf:", row));
        let kind = said.map_or_else(String::new, |d| d.kind);
        let mut j: Value = serde_json::from_slice(&written).expect("what was written is JSON");
        let mut out = String::new();
        let mut rows = |names: &[antt_ide::NameInText]| {
        let mut written = Vec::new();
        let place = &self.place;
        let said = a.diagnostics().into_iter().find(|d| d.message == why);
        let Some((p, h)) = &self.hover else {
        let term = text.get(about.start as usize..about.end as usize);
        let token = self.token.as_ref().map(|(t, s)| {
        let why = a.refused()?;
        let within = |lc: &dyn Fn(usize) -> Pos, s: &antt_ide::Span| {
        Level => "level",
        line_col: LineCol<'t>,
        made_from.as_ref(),
        made_from: Option<&DefSite>,
        match d {
        match d {
        match d {
        match position {
        match self {
        match self {
        match self {
        match self {
        Module => "module",
        None,
        Number => "numeral",
        of_a_glob: [Option<&[antt_ide::Brought]>; 2],
        off,
        off: u32,
        OperatorPart => "operator-part",
        others: &'t std::collections::BTreeMap<String, Option<String>>,
        out
        out.write_all(b",\"instantiated\":")?;
        out.write_all(b"\"hover\":")?;
        out.write_all(b"}}}")
        path: &'t str,
        path: path.to_owned(),
        path: path.to_owned(),
        Place {
        place,
        place,
        Placer {
        Projection => "projection",
        Record => "record",
        refused: Refusal::of(&*a),
        refused: Refusal::of(&*a),
        Ruleset => "ruleset",
        self.homes.push(home.kept());
        self.listed.len() - 1
        self.listed.push(home.file().into_owned());
        Severity::Error => "error",
        Severity::Information => "information",
        Severity::Warning => "warning",
        site["item"] = json!(item);
        sites.chain(in_the_hover).filter_map(|d| match d {
        Some(Refusal { why, kind })
        String => "string",
        text: &'t str,
        texts.entry(path).or_insert_with_key(|path| by(path));
        token,
        token,
        token: Option<Token>,
        Variable => "variable",
        write!(
        write!(
        write!(
        write!(
        write!(
        write!(out, "{comma}[{},{},{file},", at.start, at.end)?;
        write_rows(&self.names[0], out)?;
        write_rows(&self.names[1], out)?;
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }),
        }),
        });
        });
        };
        };
        };
        };
        };
        };
    (a.diagnostics().into_iter())
    (caught.iter())
    (diagnostics.iter())
    (from, to): (usize, usize),
    (TokenKind::ALL.into_iter()).find(|k| kind_name(*k) == word)
    ) -> Place {
    ) -> Placer<'t> {
    );
    );
    );
    );
    // (a label written tight, `p.f`, is the token `.f`, and the term is `f`)
    // (the key stands only in a site of a built module)
    /// `prelude:X` and the compiled-in text `X` have the same string in `listed`, and a place each.
    /// a file: its path
    /// a module that a host built as data, which is no file: the module's name ([`DefSite::Built`])
    /// A site as an answer gives it.
    /// a text compiled into the front end: its name ([`DefSite::BuiltIn`])
    /// beside these keys.
    /// by name, for each text compiled into the front end that a site has been in so far
    /// by path, for each other file that could be read
    /// does. A place that a host's plug-in gives may run over lines.) `None` if the file could not be read.
    /// Each candidate binding site (one, except for a name not yet disambiguated).
    /// For a program: `in` says which case it is and `name` has the name. A file has no `name`: its path is the `file` that stands
    /// For a program: one object.
    /// For a terminal: the position and token, then what hover shows (a `type:` line per line of
    /// For the file `path`, which holds `text`; `others` are the other files in which a site may stand ([`read`]).
    /// home.
    /// In an answer about a chosen stretch: the term that the answer is about, which begins at `pos`: the position just past its end, and its
    /// In one string, for a person: the first part of a [`Site`], and an answer's `file`.
    /// it; `declared:` for a set of lemmas), each definition site, each name that a glob brings or joins, the diagnostics at that position and the first few errors and
    /// One JSON object. The names' rows, of which a long type has millions, are written one by one.
    /// state, or an entry of `files_in` with the entry of `files` at its place. `None` if no answer writes those three together: a
    /// text. `None` where no term holds the stretch, which then begins at `pos`.
    /// the files that the names in the hover are bound in, each once
    /// The inverse of what an answer writes ([`Info::json`], [`write_tokens`]): the home that a site's keys `in`, `file` and `name`
    /// the kind of the diagnostic that says so (`NoModule`, `ResourceLimit`); empty if none does
    /// The names in the hover's `declared`, then those in its `instantiated` ([`Hover::declared_names`]).
    /// the panics of its own that the front end caught while it analyzed the file, and went on from ([`Analysis::caught`])
    /// The place of each in `listed`, by its name: the files, the compiled-in texts, the built modules. They are kept apart: a file at the path
    /// The position, clamped into the text.
    /// The same, with a copy of the name.
    /// The same, with the name borrowed.
    /// The whole name of the item at a site in a module that a host built ([`DefSite::Built`]).
    /// warnings elsewhere (in `antt check`'s format), and how many more the file has.
    /// What a site lies in.
    /// What each of `definitions` lies in, in their order.
    /// what each of `files` is, in their order
    /// what each of `listed` is
    /// What stands at the byte offset `off`, given the token there, if any, and the analysis's answers there. `of_a_glob`: what it brings, and what it joins.
    /// what stands at the requested position
    /// What that glob joins ([`Analysis::joins`]).
    /// What the declaration that is named here was made from ([`Analysis::made_from`]), and what that place lies in.
    /// What the glob that stands here brings into the file ([`Analysis::brings`]).
    /// Where a site starts, and the column just past its end if it ends on the line on which it starts. (A name
    /// Whether the answer is about a chosen stretch ([`info_of_a_stretch`]) and not about a position.
    /// why the analysis could not begin or go on; else `None`
    /// word that none writes under `in`; a file with a `name`, or anything else without one; a `file` that is not [`Home::file`] of the
    a: &dyn Analysis,
    a: &dyn Analysis,
    all.into_iter()
    all.into_iter().find(|by| cut_name(*by) == word)
    at: [std::collections::HashMap<String, usize>; 3],
    Built(S),
    built_in: std::cell::RefCell<std::collections::BTreeMap<&'static str, InText<'static>>>,
    by: TextAt<'_>,
    File(S),
    fn home<'d>(&'d self, d: &'d DefSite) -> Home<&'d str> {
    fn item(d: &DefSite) -> Option<String> {
    fn json(self) -> Value {
    fn new(
    fn of(a: &dyn Analysis) -> Option<Refusal> {
    fn place(
    fn place_of(&mut self, home: Home<&str>) -> usize {
    fn position(&self, d: &DefSite) -> Option<(Pos, Option<usize>)> {
    fn site(&self, d: &DefSite) -> Site {
    fn write_json(&self, out: &mut dyn std::io::Write) -> std::io::Result<()> {
    for (k, (at, file, position)) in rows.iter().enumerate() {
    for path in paths {
    front_ends: &[&dyn FrontEnd],
    front_ends: &[&dyn FrontEnd],
    front_ends: &[&dyn FrontEnd],
    here: InText<'t>,
    homes.iter().map(|home| home.lent().json()).collect()
    homes: Vec<Home>,
    if let Some(item) = item {
    keys_sorted(json!({"line": l, "column": c}))
    keys_sorted(site)
    let (brings, joins) = (a.brings(off), a.joins(off));
    let (hover, definitions, made_from) = (a.hover(off), a.definition(off), a.made_from(off));
    let a = fe.analyze(path, text);
    let a = fe.analyze(path, text);
    let a = fe.analyze(path, text);
    let about = hover.as_ref().map_or(chosen, |h| h.span);
    let all = [Cut::Display, Cut::Type, Cut::Answer, Cut::Caller];
    let all = [Severity::Error, Severity::Warning, Severity::Information];
    let brought = (brings.iter().chain(&joins).flatten()).flat_map(|name| &name.sites);
    let chosen = antt_ide::Span::new(from, from + chosen.trim().len());
    let chosen = text.get(from..to).unwrap_or("");
    let definitions = token.map_or_else(Vec::new, |_| a.definition(about.start));
    let fe = front_ends.iter().find(|f| f.handles(path, text))?;
    let fe = front_ends.iter().find(|f| f.handles(path, text))?;
    let fe = front_ends.iter().find(|f| f.handles(path, text))?;
    let from = from + (chosen.len() - chosen.trim_start().len());
    let here = line_col(text);
    let holds = |t: &Token| t.span.start <= about.start && about.end <= t.span.end;
    let hover = a.type_of(chosen);
    let in_the_hover = (hover.iter())
    let in_the_hover = (hover.iter())
    let lc = |o: u32| here(o as usize);
    let mut files = Files::default();
    let mut files = Files::default();
    let mut files = Files::default();
    let mut place = placer.place(
    let mut site = home.lent().json();
    let mut texts = std::collections::BTreeMap::new();
    let mut write = || {
    let off = offset as u32;
    let others = read(
    let others = read(
    let others = read(a.other_files(), read_by);
    let place = Placer::new(path, text, &others, line_col).place(
    let placer = Placer::new(path, text, &others, line_col);
    let placer = Placer::new(path, text, &others, line_col);
    let sites = (definitions.iter().chain(&made_from)).chain(brought);
    let token = (a.tokens().into_iter())
    let token = (hover.as_ref()).and_then(|_| a.tokens().into_iter().find(holds));
    line_col: LineCol<'_>,
    line_col: LineCol<'_>,
    line_col: LineCol<'_>,
    line_col: LineCol<'_>,
    line_col: LineCol<'_>,
    line_col: LineCol<'t>,
    listed: Vec<String>,
    match by {
    match k {
    match severity {
    offset: usize,
    out.write_all(b"[")?;
    out.write_all(b"]")
    out: &mut dyn std::io::Write,
    out: &mut dyn std::io::Write,
    out: &mut dyn std::io::Write,
    path: &'t str,
    path: &str,
    path: &str,
    path: &str,
    path: &str,
    path: &str,
    paths: impl IntoIterator<Item = String>,
    place.of_a_stretch = true;
    place.term = place.hover.is_some().then(|| {
    Prelude(S),
    pub brings: Option<Vec<BroughtRow>>,
    pub caught: Vec<antt_ide::Caught>,
    pub definitions: Vec<Site>,
    pub diagnostics: Diagnostics,
    pub files: Vec<String>,
    pub fn file(self) -> Cow<'a, str> {
    pub fn json(&self) -> Value {
    pub fn kept(self) -> Home {
    pub fn lent(&self) -> Home<&str> {
    pub fn read(within: &str, file: &'a str, name: Option<&'a str>) -> Option<Home<&'a str>> {
    pub fn render(&self) -> String {
    pub homes: Vec<Home>,
    pub homes: Vec<Home>,
    pub hover: Option<(Pos, Hover)>,
    pub joins: Option<Vec<BroughtRow>>,
    pub kind: String,
    pub made_from: Option<(Site, Home)>,
    pub names: [Vec<NameRow>; 2],
    pub of_a_stretch: bool,
    pub path: String,
    pub place: Place,
    pub pos: Pos,
    pub refused: Option<Refusal>,
    pub term: Option<(Pos, String)>,
    pub token: Option<(Token, String)>,
    pub why: String,
    read_by: TextAt<'_>,
    site["column"] = json!(lc.map(|x| x.0.1));
    site["end_column"] = json!(lc.and_then(|x| x.1));
    site["file"] = json!(p);
    site["line"] = json!(lc.map(|x| x.0.0));
    Some(Info {
    Some(Info {
    Some(write_tokens_of(&*a, path, text, line_col, out))
    std::fs::read_to_string(path).ok()
    text: &'t str,
    text: &str,
    text: &str,
    text: &str,
    text: &str,
    text: &str,
    texts
    there: std::collections::BTreeMap<&'t str, InText<'t>>,
    use TokenKind::*;
    v
    v.sort_all_objects();
    write().map(|()| Refusal::of(a))
    write_tokens_reading(a, path, text, line_col, &from_disk, out)
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Default)]
) -> Option<Info> {
) -> Option<Info> {
) -> Option<std::io::Result<Option<Refusal>>> {
) -> std::collections::BTreeMap<String, Option<String>> {
) -> std::io::Result<Option<Refusal>> {
) -> std::io::Result<Option<Refusal>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`docs/tooling.md`: "every query it answers … is also a command-line/JSON query, because the
//! [`antt_ide::Analysis`]; only the rendering differs: plain text for a terminal, or one JSON
//! `antt info FILE:LINE:COL` and `antt tokens FILE` — the editor's questions asked from the command line
//! `data-type`), not the editor legend's.
//! agent will mostly use the latter and reviewers the former"). Same front ends, same
//! object (`antt info --json`; `antt tokens` always). Kinds are named in antt's words (`constructor`,
/// ([`DefSite::Built`]). The first part is for a person to read: a program goes by the site's [`Home`], which stands beside it.
/// [`Analysis::caught`], for a program: an array, empty where nothing was caught.
/// [`Home::read`] lends what it was given.
/// [`info`] for a chosen stretch of `text`, the bytes `from..to`: the type of the term that stands there ([`Analysis::type_of`]), and the
/// [`info`] for a whole file, from one analysis of it, written to `out` as one JSON object: under `tokens`, what
/// [`info`]'s answer, before rendering.
/// [`write_tokens_of`] for a host some of whose texts are no files on disk: `read_by` gives the text at each path under which the
/// [`write_tokens`] from an analysis that is already made: `a` is a front end's analysis of `text`, the file `path`. For a
/// `diagnostics`, `refused` and `caught`, which stand once. It is written token by token, so that one token's answer is
/// `None` if no front end reads the file.
/// `prelude:` and the text's name. For a module that a host built as data, which is no file, the file reads `built:` and the
/// `v` with each object's keys sorted, so that the text is the same in every build. serde_json does this itself unless it is built with `preserve_order`, as a workspace around this one may build it.
/// A 1-based (line, column-in-characters) position, as people read it.
/// A binding site: the file and, when it could be read, the position in it at which the site starts and the
/// A name in a hover's text: the bytes of that text at which it is written; its binding site's file, as a place in
/// A name that a glob brings or joins: the name as a text writes it, the kind that a token of it has, each of its binding sites with what that lies in, and
/// An answer's `files_in`: for each entry of `files`, at the same place, what it is.
/// An answer's word for each bound at which a text is cut.
/// An answer's word for each severity of a diagnostic.
/// analysis places something ([`Analysis::other_files`]), or `None` if there is none, and the disk is not asked. `read_by` is asked once
/// antt's word for each token kind (the editor legend's names live in `server`).
/// caller that asks the analysis other things too, and would not make it twice.
/// column just past its end, if it ends on the same line. For a text compiled into the front end the file reads
/// Each diagnostic of a file: where it starts and ends, the diagnostic, and where each of its related
/// Each name as six numbers: where it starts and ends in its text (byte offsets, half-open), its binding site's
/// each name.
/// file's diagnostics. White space at the stretch's ends does not count. [`Place::term`] says which term the answer is about. Where that is one
/// file, and the line, the column and the end column there (`null` where there is none).
/// For a path, the text that lies there; `None` if there is none, or it cannot be read.
/// For a text, the function that gives the [`Pos`] of a byte offset in it: the front end's convention,
/// for each path. The text is what a place's line and columns are counted in, so a place under a path with no text has none.
/// from an offset, so that a text's line starts are found once, however many offsets are asked.
/// handles it): the token there, the hover, the definition site, and the file's diagnostics.
/// held at a time and not the file's. `None` if no front end reads the file; else, once all is written, why
/// module's name, there is no position, and the last part is the item's whole name, or `None` for the module as a whole
/// passed in so that this crate does not restate it. It takes the text first and returns the function
/// places ([`Diagnostic::related`], in that order) starts and ends.
/// punctuation), in source order, each with the keys of [`Info::json`] other than `version`, `file`, `files`, `files_in`,
/// reader of the form before could misread the answer.
/// Says where binding sites stand, in lines and columns.
/// stands at the first byte of each of its tokens ([`Analysis::tokens`]: what the editor colors, so no
/// The [`Pos`] of a byte offset in one text.
/// the analysis was refused, as [`Info::refused`].
/// the answer's list of files ([`Info::files`]); and the site's position, as in a [`Site`].
/// The bound that an answer writes as `word` ([`cut_name`]); `None` for any other word.
/// The files that the names in an answer's hovers are bound in, each once, in the order in which the answer comes
/// The kind that an answer writes as `word` ([`kind_name`]); `None` for any other word.
/// The severity that an answer writes as `word` ([`severity_name`]); `None` for any other word.
/// The text of each of `paths`, as `by` gives it, asked once (`None`: it cannot be read).
/// The text of the file at `path`.
/// to them. A name gives its file by the file's place in this list, so that a path is written once and not for
/// token, a name for the most part, the answer has the token and its definition sites, as at a position; else it has neither.
/// What a site lies in, with that thing's own name, whole. `S` is the type of the name: an answer keeps `String`s, and
/// What is at byte `offset` of `text` (the file `path`, analyzed by the first front end that
/// What stands at one position. Positions are 1-based (line, column in characters).
/// Where something starts and ends.
/// whether the glob passes on the right to unfold it ([`antt_ide::Brought::unfoldable`]).
/// Which form [`Info::json`] and [`write_tokens`] give (docs/tooling.md says what each form held). It goes up when a
/// Why an analysis could not begin or go on ([`antt_ide::Analysis::refused`]).
const VERSION: u32 = 3;
fn caught_json(caught: &[antt_ide::Caught]) -> Value {
fn diagnostics(a: &dyn Analysis, text: &str, line_col: LineCol<'_>) -> Diagnostics {
fn diagnostics_json(diagnostics: &Diagnostics) -> Value {
fn from_disk(path: &str) -> Option<String> {
fn homes_json(homes: &[Home]) -> Value {
fn keys_sorted(mut v: Value) -> Value {
fn pos_json((l, c): &Pos) -> Value {
fn read(
fn site_json((p, lc, item): &Site, home: &Home) -> Value {
fn write_rows(rows: &[NameRow], out: &mut dyn std::io::Write) -> std::io::Result<()> {
impl Files {
impl Home {
impl Info {
impl Place {
impl Refusal {
impl<'a> Home<&'a str> {
impl<'t> Placer<'t> {
pub enum Home<S = String> {
pub fn cut_name(by: Cut) -> &'static str {
pub fn cut_named(word: &str) -> Option<Cut> {
pub fn info(
pub fn info_of_a_stretch(
pub fn kind_name(k: TokenKind) -> &'static str {
pub fn kind_named(word: &str) -> Option<TokenKind> {
pub fn severity_name(severity: Severity) -> &'static str {
pub fn severity_named(word: &str) -> Option<Severity> {
pub fn write_tokens(
pub fn write_tokens_of(
pub fn write_tokens_reading(
pub struct Info {
pub struct Place {
pub struct Refusal {
pub type BroughtRow = (String, TokenKind, Vec<(Site, Home)>, bool);
pub type Diagnostics = Vec<(Pos, Pos, Diagnostic, Vec<Range>)>;
pub type InText<'t> = Box<dyn Fn(usize) -> Pos + 't>;
pub type LineCol<'a> = &'a dyn for<'t> Fn(&'t str) -> InText<'t>;
pub type NameRow = (antt_ide::Span, usize, Option<(Pos, Option<usize>)>);
pub type Pos = (usize, usize);
pub type Range = (Pos, Pos);
pub type Site = (String, Option<(Pos, Option<usize>)>, Option<String>);
pub type TextAt<'a> = &'a dyn Fn(&str) -> Option<String>;
struct Files {
struct Placer<'t> {
use antt_ide::{Analysis, Cut, DefSite, Diagnostic, FrontEnd, Hover, Severity, Token, TokenKind};
use serde_json::{Value, json};
use std::borrow::Cow;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
