// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lines of a checked file that any reader goes by. The others are the writer's own, for its cache: they are handed on unread.

use crate::bytes::fit;
use crate::envelope::{
    FORMAT, LINE_KEYS, as_the_file_states, content_hash, digest_of, head_digest_of, line_end,
};
use crate::reads::{Led, OwnedRead, Read, ReadsIn, Walked};
use crate::span::{Handle, Span};
use serde_json::Value;
use std::sync::Arc;

/// What a file states of itself.
#[derive(Clone, Debug, Default)]
pub struct Stated {
    pub kernel: String,
    pub module: String,
    pub library: String,
    pub source: String,
    /// direct imports: module name and, where this module's scope check went through its table, the table's hash
    /// ([`SeenLine::tables`])
    pub imports: Vec<SeenLine>,
    /// of a PART of a module (`antt_elab::carried`; `--@ part`): which `mod` lines on the way down to the module are not `pub` (`session/tree.rs`, `lines_not_pub`)
    pub part: Option<u64>,
    /// the module's own content hash (`--@ content`, format 23); empty for a source-only marker; of a part, with `+` and its seal behind it
    pub content: String,
    /// the hashes of the module's own table (`shallow_exports_hash`; `--@ exports`, format 26): of its `pub` rows,
    /// and of all its rows. What a run holds its readers' lines to while the module is unopened
    pub tables: [String; 2],
    /// whether the module reached, where the file was written, a module that came as a part (`--@ over-parts`; `antt_elab::carried`):
    /// then it may have reached less there than it reaches where all is whole
    pub over_parts: bool,
    /// the rows of the module's table under each spelling by which it passes on an item of another module, or a module (`--@ passes`, `--@ applies`), and the texts that a member covers (`--@ covers`)
    pub passes: Vec<Row>,
    /// how many bytes of the body region, between the items and the reads, are the list of what the module shows
    /// (`--@ shows`, format 26; [`Stated::parsed_shows`])
    pub shows: usize,
    /// the `--@ reads` line: whether the file carries EVERY read this module's groups made of
    /// other modules' items, and then how many and in how many bytes at the END of the body
    /// region (decoded only when `Header::valid_for` needs them — most loads never do — by
    /// [`Stated::parsed_reads`]); `Incomplete` when the writer did not have them all — then what
    /// the module looked at is not known, and no run takes the file
    pub reads: ReadsSection,
    /// the module's imports AS WRITTEN in its source, in source order, the built-in modules
    /// left out (format 11) — what the import graph is built from without parsing the source
    pub imports_written: Option<Vec<String>>,
    /// how many surface declarations the module admitted (all of them, except in a file in part: [`Stated::in_part`]) — what a
    /// summary counts for a module it loaded
    pub declarations: usize,
    /// how many kernel items the body holds (`--@ items`, format 24): what a run says of a module that it does
    /// not open
    pub items: usize,
    /// how many bytes the file's directory takes, which stands behind the items (`--@ directory`, format 45; [`crate::directory`]). A part has
    /// its index there ([`crate::parts::index`])
    pub directory: usize,
    /// the limits that the module was elaborated under (`--@ limits`, format 15), one entry for each
    /// line; empty for a source-only marker, which has no such line (an artifact without one is
    /// refused by [`Stated::parse`])
    pub made_under: Vec<MadeUnder>,
    /// the native extensions whose module the source names (`--@ natives`, format 16); `None` for
    /// a source-only marker, which has no such line
    pub natives: Option<Vec<String>>,
    /// the modules that the reading of the text's names led to (`--@ walked`, format 34): what `antt_elab::session::ModuleReport::walked`
    /// says of a module that is taken from its file. antt's tests of a file's validity do not read it
    pub walked: Vec<Walked>,
    /// the leaves of the header's `use` lines that nothing uses (`--@ unused`, format 37), by their places
    pub unused: Vec<Span>,
    /// the host's handle for each ticket of a built module's table (`--@ handles`, format 39; `antt_elab::names::NameTable::place`)
    pub handles: Vec<Handle>,
    /// the reports of the module's declarations that stand in by their signatures, for their holes or with their bodies refused
    /// (`--@ holes`, format 17), encoded; `None` for a source-only marker, which has no such line
    pub holes: Option<ReportJson>,
    /// the reports of the module's declarations that are axioms (`--@ axioms`, format 41), encoded; `None` for a source-only marker
    pub axioms: Option<ReportJson>,
    /// the axioms that the module's kernel items rest on (`--@ rests-on`, format 52); `None` for a source-only marker
    pub rests_on: Option<Vec<RestedOn>>,
    /// the reports of the module's declarations that were plainly skipped (`--@ skipped`, format 53; `antt_elab::incr::reuse::is_plainly_skipped`), encoded; `None`: the file has no such
    /// line, and the module no such declaration
    pub skipped: Option<ReportJson>,
    /// the declared names of the module's other declarations that were not admitted (`--@ refused`, format 53): while there is one, the file serves the module's readers alone, and a
    /// run checks the module itself anew ([`Stated::in_part`]), unless the record of what was judged keeps its refusals
    pub refused: Vec<String>,
    /// the `--@ interface` line's JSON as bytes, and what it parses to: parsed when first asked for
    /// ([`Stated::interface`]): few modules that are left unopened are asked
    pub interface_line: Option<Arc<[u8]>>,
    pub interface: std::sync::OnceLock<Option<Value>>,
    /// the checksum of the lines before this one, as written (`--@ head`, format 25), and where the line begins; see
    /// [`Stated::head_intact`]
    pub head: Option<(String, usize)>,
    /// [`crate::envelope::seal_of`] (`--@ seal`, format 98)
    pub seal: String,
    /// the checksum of the file except this line, as written (`--@ digest`); see [`Stated::intact`]
    pub digest: Option<String>,
    /// a source-only mark rather than an artifact
    pub source_only: bool,
    /// a source-only mark's reason (`NotWritten`, debug-printed)
    pub why: String,
    /// where the body starts: just past the `--@ body N` line that ends the header (the file's
    /// length for a source-only mark, which has no body)
    pub body_start: usize,
}

/// The reader of a writer's own lines.
pub trait OwnLines {
    /// `line` is the whole line, `val` what stands behind its `key`.
    fn take(&mut self, key: &str, val: &str, line: &str) -> Result<(), String>;
    /// The key of a line that a file with a body must have, and this one lacks.
    fn lacks(&self) -> Option<&'static str>;
}

/// Takes each line whose key is known, and doesn't read it.
impl OwnLines for () {
    fn take(&mut self, key: &str, _: &str, _: &str) -> Result<(), String> {
        match LINE_KEYS.iter().any(|it| it.0 == key) {
            true => Ok(()),
            false => Err(format!("unknown header key {key}")),
        }
    }

    fn lacks(&self) -> Option<&'static str> {
        None
    }
}

impl Stated {
    /// The lines at the top of `bytes`, a whole file. The writer's own lines aren't checked, so it takes files that antt refuses.
    pub fn parse(bytes: &[u8]) -> Result<Stated, String> {
        Stated::default().parsed_on(None, bytes, 0, (false, true), &mut ())
    }

    /// [`Stated::parse`] from byte `pos` of `bytes` on: from 0, or from just behind the `head` line. `self` and `version`: what the lines before that gave.
    pub fn parsed_on(
        self,
        mut version: Option<String>,
        bytes: &[u8],
        mut pos: usize,
        (head_alone, with_the_interface): (bool, bool),
        own: &mut dyn OwnLines,
    ) -> Result<Stated, String> {
        let mut h = self;
        let mut body_len: Option<usize> = None;
        let mut seen_reads = false;
        while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
            let end = line_end(bytes, pos);
            // (by far the longest line: kept as it is, and read when somebody asks: [`Stated::interface`])
            if let Some(json) = bytes[pos..end].strip_prefix(b"--@ interface ") {
                if h.head.is_none() || h.interface_line.is_some() {
                    return Err("an interface line before the head line, or a second one".into());
                }
                h.interface_line = Some(if with_the_interface { json } else { &[] }.into());
                pos = end;
                continue;
            }
            let line = std::str::from_utf8(&bytes[pos..end])
                .map_err(|_| "a header line that is not UTF-8".to_string())?
                .trim_end_matches('\n');
            let line_start = std::mem::replace(&mut pos, end);
            let rest = &line["--@ ".len()..];
            let (key, val) = rest.split_once(' ').unwrap_or((rest, ""));
            if h.head.is_some() && !matches!(key, "digest" | "body") {
                return Err(format!(
                    "a {key} line after the head line, which does not seal it"
                ));
            }
            match key {
                // (checked at once, so that an older format's lines below are not misreported as
                // malformed)
                "antt-checked" => {
                    let v = val.trim();
                    if v != FORMAT.to_string() {
                        return Err(format!("format {v}, this build reads {FORMAT}"));
                    }
                    version = Some(v.to_string());
                }
                "antt-source-only" => {
                    h.source_only = true;
                    version = Some(val.trim().to_string());
                }
                "seal" => h.seal = val.to_string(),
                "kernel" => h.kernel = val.to_string(),
                "module" => h.module = val.to_string(),
                "library" => h.library = val.to_string(),
                "source" => h.source = val.to_string(),
                "import" => (h.imports)
                    .push(SeenLine::parse(val).ok_or_else(|| format!("bad {key} line: {line}"))?),
                "part" => {
                    h.part = Some((val.trim().parse()).map_err(|e| format!("bad part line: {e}"))?)
                }
                "content" => h.content = val.to_string(),
                "exports" => match val.split_once(' ') {
                    Some((outside, whole)) if !whole.contains(' ') => {
                        h.tables = [outside.to_string(), whole.to_string()]
                    }
                    _ => return Err(format!("bad exports line: {line}")),
                },
                "shows" => {
                    h.shows = (val.trim().parse()).map_err(|e| format!("bad shows line: {e}"))?
                }
                "passes" | "applies" => match val.split(' ').collect::<Vec<_>>()[..] {
                    [
                        mark @ ("pub" | "own"),
                        kind @ ("item" | "module"),
                        spelling,
                        name,
                        ref gives @ ..,
                    ] if gives.len() == usize::from(key == "applies") => {
                        let (public, module) = (mark == "pub", kind == "module");
                        let gives = gives.first().map(|it| it.to_string());
                        let row = Row::new(spelling.into(), name.into(), public, module);
                        h.passes.push(row.giving(gives))
                    }
                    _ => return Err(format!("bad {key} line: {line}")),
                },
                "covers" => match val.split_once(' ') {
                    Some((mark @ ("pub" | "own"), text)) if !text.contains(' ') => {
                        h.passes.push(Row::covers(text.into(), mark == "pub"))
                    }
                    _ => return Err(format!("bad covers line: {line}")),
                },
                "over-parts" => h.over_parts = true,
                "reads" if seen_reads => return Err("two reads lines".into()),
                "reads" => {
                    seen_reads = true;
                    let mut parts = val.split(' ');
                    h.reads = match (parts.next(), parts.next(), parts.next(), parts.next()) {
                        (Some("complete"), Some(n), Some(b), None) => {
                            let bytes: usize =
                                b.parse().map_err(|e| format!("bad reads line: {e}"))?;
                            // ("ARD2" and two counts at the least)
                            if bytes < 6 {
                                return Err(format!(
                                    "bad reads line (a {bytes}-byte blob): {line}"
                                ));
                            }
                            ReadsSection::Complete {
                                count: n.parse().map_err(|e| format!("bad reads line: {e}"))?,
                                bytes,
                            }
                        }
                        (Some("incomplete"), None, None, None) => ReadsSection::Incomplete,
                        _ => return Err(format!("bad reads line: {line}")),
                    };
                }
                "imports-written" => {
                    h.imports_written =
                        Some(val.split_ascii_whitespace().map(String::from).collect())
                }
                "declarations" => {
                    h.declarations = val
                        .trim()
                        .parse()
                        .map_err(|e| format!("bad declarations line: {e}"))?
                }
                "items" => {
                    h.items = (val.trim().parse()).map_err(|e| format!("bad items line: {e}"))?
                }
                "directory" => {
                    h.directory =
                        (val.trim().parse()).map_err(|e| format!("bad directory line: {e}"))?
                }
                "limits" => h.made_under.push(MadeUnder::parse_line(val)?),
                "natives" if h.natives.is_some() => return Err("two natives lines".into()),
                "natives" => {
                    h.natives = Some(val.split_ascii_whitespace().map(String::from).collect())
                }
                "walked" => {
                    h.walked = (walked_on(val).filter(|_| h.walked.is_empty()))
                        .ok_or_else(|| format!("bad walked line: {line}"))?;
                }
                "unused" => {
                    let words: Vec<&str> = val.split_ascii_whitespace().collect();
                    let place = |w: &str| {
                        w.parse::<u32>()
                            .map_err(|e| format!("bad unused line: {e}"))
                    };
                    // (one line, of two words for each leaf)
                    if !words.len().is_multiple_of(2) || !h.unused.is_empty() {
                        return Err(format!("bad unused line: {line}"));
                    }
                    for row in words.chunks(2) {
                        let (start, end) = (place(row[0])?, place(row[1])?);
                        if end < start {
                            return Err(format!("bad unused line: {line}"));
                        }
                        h.unused.push(Span { start, end });
                    }
                }
                "handles" => {
                    if !h.handles.is_empty() {
                        return Err(format!("bad handles line: {line}"));
                    }
                    for word in val.split_ascii_whitespace() {
                        let handle = word.parse::<u32>();
                        let handle = handle.map_err(|e| format!("bad handles line: {e}"))?;
                        h.handles.push(Handle(handle));
                    }
                }
                "holes" if h.holes.is_some() => return Err("two holes lines".into()),
                "holes" => {
                    let v: Value =
                        serde_json::from_str(val).map_err(|e| format!("bad holes line: {e}"))?;
                    if !v.is_array() {
                        return Err("bad holes line: not a list".into());
                    }
                    h.holes = Some(ReportJson(v));
                }
                "axioms" if h.axioms.is_some() => return Err("two axioms lines".into()),
                "axioms" => {
                    let v: Value =
                        serde_json::from_str(val).map_err(|e| format!("bad axioms line: {e}"))?;
                    if !v.is_array() {
                        return Err("bad axioms line: not a list".into());
                    }
                    h.axioms = Some(ReportJson(v));
                }
                "rests-on" if h.rests_on.is_some() => return Err("two rests-on lines".into()),
                "rests-on" => h.rests_on = Some(rested_on(val)?),
                "skipped" if h.skipped.is_some() => return Err("two skipped lines".into()),
                "skipped" => {
                    let v: Value =
                        serde_json::from_str(val).map_err(|e| format!("bad skipped line: {e}"))?;
                    if v.as_array().is_none_or(Vec::is_empty) {
                        return Err("bad skipped line: not a list, or an empty one".into());
                    }
                    h.skipped = Some(ReportJson(v));
                }
                "refused" if !h.refused.is_empty() => return Err("two refused lines".into()),
                "refused" => {
                    h.refused =
                        serde_json::from_str(val).map_err(|e| format!("bad refused line: {e}"))?;
                    if h.refused.is_empty() {
                        return Err("bad refused line: an empty list".into());
                    }
                }
                "head" => {
                    h.head = Some((val.to_string(), line_start));
                    if head_alone {
                        break;
                    }
                }
                "digest" if h.digest.is_some() => return Err("two digest lines".into()),
                "digest" => h.digest = Some(val.to_string()),
                "why" => h.why = val.to_string(),
                "body" => {
                    body_len = Some(
                        val.trim()
                            .parse()
                            .map_err(|e| format!("bad body line: {e}"))?,
                    );
                    break;
                }
                _ => own.take(key, val, line)?,
            }
        }
        h.body_start = pos;
        // (a graph holds thousands of heads)
        fit(&mut h.imports);
        fit(&mut h.passes);
        match version.as_deref() {
            Some(v) if v == FORMAT.to_string() => {}
            Some(v) => return Err(format!("format {v}, this build reads {FORMAT}")),
            None => return Err("not an antt checked artifact".into()),
        }
        // (of a head alone, which ends at its `head` line, all is asked that does not go by the body)
        let body_len = match head_alone && h.head.is_some() {
            true if pos != bytes.len() => return Err("bytes after the head line".into()),
            true if !bytes.ends_with(b"\n") => return Err("the head line is cut short".into()),
            true => Some(None),
            false => body_len.map(Some),
        };
        match body_len {
            Some(Some(n)) if bytes.len() - pos != n => Err(format!(
                "damaged: the header announces a body of {n} bytes, {} follow",
                bytes.len() - pos
            )),
            Some(Some(n)) if h.reads.bytes() > n => Err(format!(
                "damaged: the reads line claims {} bytes of a {n}-byte body",
                h.reads.bytes()
            )),
            Some(Some(n)) if h.shows > n - h.reads.bytes() => Err(format!(
                "damaged: the shows line claims {} bytes of a {n}-byte body",
                h.shows
            )),
            Some(Some(n)) if h.directory > n - h.reads.bytes() - h.shows => Err(format!(
                "damaged: the directory line claims {} bytes of a {n}-byte body",
                h.directory
            )),
            Some(_) if let Some(key) = own.lacks() => Err(format!("no {key} line")),
            Some(_) if h.made_under.is_empty() => Err("no limits line".into()),
            Some(_) if h.natives.is_none() => Err("no natives line".into()),
            Some(_) if h.holes.is_none() => Err("no holes line".into()),
            Some(_) if h.axioms.is_none() => Err("no axioms line".into()),
            Some(_) if h.rests_on.is_none() => Err("no rests-on line".into()),
            Some(_) if h.content.is_empty() => Err("no content line".into()),
            Some(_) if h.tables[0].is_empty() => Err("no exports line".into()),
            Some(_) if h.head.is_none() => Err("no head line".into()),
            Some(_) => Ok(h.with_a_parts_seal()),
            None if h.source_only => Ok(h),
            None => Err("no body line".into()),
        }
    }

    /// The lines of a module's file, for [`crate::envelope::sealed`]. `own`: the writer's own lines under a key, each with its line end.
    pub fn lines(&self, own: &dyn Fn(&str) -> String) -> String {
        let words = |all: &Option<Vec<String>>| all.as_deref().unwrap_or_default().join(" ");
        let report = |it: &Option<ReportJson>| it.as_ref().map(|it| it.0.to_string());
        let mut out = String::new();
        for (key, _) in LINE_KEYS {
            let val = match key {
                "antt-checked" => Some(FORMAT.to_string()),
                "kernel" => Some(self.kernel.clone()),
                "module" => Some(self.module.clone()),
                "library" => Some(self.library.clone()),
                "source" => Some(self.source.clone()),
                "content" => Some(self.content.clone()),
                "exports" => Some(self.tables.join(" ")),
                "shows" => Some(self.shows.to_string()),
                "import" => {
                    out.extend(self.imports.iter().map(|it| it.line(key)));
                    None
                }
                // (the three kinds stand together, in the rows' order)
                "passes" => {
                    out.extend(self.passes.iter().map(|row| line_of_a_row(row, row.public)));
                    None
                }
                "over-parts" => {
                    out += if self.over_parts {
                        "--@ over-parts\n"
                    } else {
                        ""
                    };
                    None
                }
                // (names are runs of non-blank characters, so a list with blanks between is unambiguous)
                "imports-written" => Some(words(&self.imports_written)),
                "declarations" => Some(self.declarations.to_string()),
                "limits" => {
                    out.extend(self.made_under.iter().map(|it| it.line()));
                    None
                }
                "natives" => Some(words(&self.natives)),
                "walked" => Some(Vec::from_iter(self.walked.iter().map(Walked::words)).join(" ")),
                "unused" => {
                    let place = |at: &Span| format!("{} {}", at.start, at.end);
                    Some(Vec::from_iter(self.unused.iter().map(place)).join(" "))
                }
                "handles" => {
                    Some(Vec::from_iter(self.handles.iter().map(|it| it.0.to_string())).join(" "))
                }
                "holes" => report(&self.holes),
                "axioms" => report(&self.axioms),
                "rests-on" => {
                    let all = self.rests_on.iter().flatten();
                    Some(Value::from_iter(all.map(|it| vec![&*it.module, &*it.name])).to_string())
                }
                "skipped" => report(&self.skipped),
                "refused" => {
                    (!self.refused.is_empty()).then(|| Value::from(&self.refused[..]).to_string())
                }
                "reads" => Some(match self.reads {
                    ReadsSection::Complete { count, bytes } => format!("complete {count} {bytes}"),
                    ReadsSection::Incomplete => "incomplete".into(),
                }),
                "items" => Some(self.items.to_string()),
                "directory" => Some(self.directory.to_string()),
                "interface" => {
                    (self.interface_line.as_deref()).map(|it| String::from_utf8_lossy(it).into())
                }
                "seal" | "antt-source-only" | "why" | "part" | "applies" | "covers" | "head"
                | "digest" | "body" => None,
                _ => {
                    out += &own(key);
                    None
                }
            };
            if let Some(val) = val {
                out.extend(["--@ ", key, " ", &val, "\n"]);
