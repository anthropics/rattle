// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The REUSE RULE's two halves (crate::incr; design note "Per-declaration reuse within a file"):
//! making a [`Record`] of a group this run elaborated and admitted (or, under `--allow-holes`, holds
//! by its signature: [`stands_by_its_signature`]), and INSTALLING a record in
//! place of elaborating a group: its kernel items, admitted on trust
//! (`crate::artifact::take_on_trust`), its table
//! rows, its report re-anchored to where the group now stands.
//! [`crate::session`] decides WHEN (key found, every read holds); this file is the HOW.

use crate::artifact::{binder_from_json, binder_json};
use crate::records::{ItemBlob, Record, RecordKey, ReportJson, Rows};
use crate::report::{Note, keys_sorted};
use crate::session::{AuxReport, DeclCounters, DeclReport, DeclSteps, Status};
use crate::span::Span;
use antt_formats::rows::AsJson as _;
use antt_terms::Globals;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::DataId;
use serde_json::{Value, json};

/// A pack that was saved with records which this run made: where it lies, its module and library, and their keys.
#[derive(Debug)]
pub(crate) struct Saved(
    pub std::path::PathBuf,
    [String; 2],
    Vec<crate::records::RecordKey>,
);

pub(crate) type AllSaved = std::sync::Arc<std::sync::Mutex<Vec<Saved>>>;

impl Saved {
    /// Takes those records out of the file again. If nothing is left, or that fails, the file is removed.
    pub(crate) fn take_back(&self) -> std::io::Result<()> {
        let Saved(path, [module, library], made) = self;
        let mut pack = crate::records::Pack::read(path, module, library).0;
        made.iter().for_each(|it| pack.remove(it));
        match pack.is_empty() || pack.save(path).is_err() {
            true => std::fs::remove_file(path),
            false => Ok(()),
        }
    }
}

/// A file's record pack as a session holds it: where it lives, its contents, and whether it is to
/// be written back ([`PackFile::to_be_written`]).
#[derive(Debug)]
pub struct PackFile {
    pub path: std::path::PathBuf,
    pub pack: crate::records::Pack,
    /// this run added a record to the pack or took one out, or installed one after a mark was found
    /// old (`crate::records::Pack::marks_due`)
    pub dirty: bool,
    /// what this run spent on the pack, for the cache-debug line ([`PackStats`])
    pub stats: PackStats,
    /// In a run under `--allow-holes`: `session::key_prefix` of the same options without the flag.
    pub(crate) prefix_without_the_flag: Option<Vec<u8>>,
    /// the key that the group in hand has by that prefix
    pub(crate) key_without_the_flag: Option<crate::records::RecordKey>,
    /// the same, if the pack has a record under it and none under the run's own key
    pub(crate) found_without_the_flag: Option<crate::records::RecordKey>,
    /// the place of the pack, in a directory below the cache, that lent its records to this one: as text for a message
    pub(crate) lent_by: Option<String>,
    /// where [`PackFile::save`] notes what it has written
    pub(crate) saved: Option<AllSaved>,
    /// for this crate's tests: [`PackFile::save`] answers as if the pack's own read-back had refused it
    /// (`crate::session::FaultAt::PackNotReadBack`)
    #[cfg(test)]
    pub(crate) spoiled: bool,
}

/// One file's record-pack accounting for a run, reported under `ANTT_CACHE_DEBUG`. Not
/// counted anywhere here: the reads the scope checker and the elaborator record DURING a group's
/// elaboration, and an install's own time (a successful one's is charged to the group's first
/// declaration as kernel and elaboration time; a declined one's to nothing).
#[derive(Debug, Default, Clone, Copy)]
pub struct PackStats {
    /// groups installed from a record this run
    pub installed: usize,
    /// records made and put in the pack this run
    pub made: usize,
    /// always 0: a record whose install fails is declined, and its group is elaborated
    pub dropped: usize,
    /// reading and decoding the pack when the file's check starts
    pub open_micros: u64,
    /// per group, before it: computing its key and scope reads,
    /// finding a record and validating its reads (and printing the per-group cache-debug notes,
    /// which fire only when this accounting is itself shown)
    pub lookup_micros: u64,
    /// per group, after it: digesting its items' traces, sealing its reads, and — for an
    /// admitted group — encoding the record (items, report, rows)
    pub make_micros: u64,
    /// the pack's write at the end of the file (pruning, encoding, writing), when it was written;
    /// and the records and bytes it then holds
    pub save_micros: u64,
    pub written: bool,
    pub records: usize,
    pub bytes: usize,
}

impl PackFile {
    /// The pack at `path` for `module` of `library` — empty when there is none or it is not
    /// usable (`why` then says so, for the cache-debug line).
    pub fn open(
        path: std::path::PathBuf,
        module: &str,
        library: &str,
    ) -> (PackFile, Option<String>) {
        let started = std::time::Instant::now();
        let (pack, why) = crate::records::Pack::read(&path, module, library);
        let stats = PackStats {
            open_micros: started.elapsed().as_micros() as u64,
            ..PackStats::default()
        };
        (
            PackFile {
                path,
                pack,
                dirty: false,
                stats,
                prefix_without_the_flag: None,
                key_without_the_flag: None,
                found_without_the_flag: None,
                lent_by: None,
                saved: None,
                #[cfg(test)]
                spoiled: false,
            },
            why,
        )
    }

    /// Whether [`PackFile::save`] is to write: the pack is dirty, or this run used some of its records
    /// and it holds more than twice as many (`crate::records::Pack::overgrown`). Asked when the
    /// file's groups are through.
    pub fn to_be_written(&self) -> bool {
        self.dirty || self.pack.overgrown()
    }

    /// Write the pack back if it is [`PackFile::to_be_written`]. Returns the run's [`PackStats`],
    /// with the write's time, record count and size filled in when it wrote.
    pub fn save(mut self) -> std::io::Result<PackStats> {
        #[cfg(test)]
        if self.spoiled {
            let kind = std::io::ErrorKind::InvalidData;
            return Err(std::io::Error::new(kind, "a test's fault"));
        }
        if self.to_be_written() {
            let started = std::time::Instant::now();
            self.stats.bytes = self.pack.save(&self.path)?;
            self.stats.save_micros = started.elapsed().as_micros() as u64;
            self.stats.written = true;
            if let Some(all) = self.saved.as_ref().filter(|_| self.stats.made > 0) {
                let (of, made) = self.pack.made();
                let mut all = all.lock().expect("nothing unwinds under it");
                all.push(Saved(self.path.clone(), of, made));
            }
            self.stats.records = self.pack.len();
        }
        Ok(self.stats)
    }

    /// The bytes [`PackFile::save`] would write, for someone else to write them; `None` if it would
    /// write nothing.
    pub fn bytes(mut self) -> std::io::Result<Option<Vec<u8>>> {
        let mut bytes = None;
        if self.to_be_written() {
            self.pack.save_by(|b| {
                bytes = Some(b.to_vec());
                Ok(())
            })?;
        }
        Ok(bytes)
    }
}

/// Why a record was NOT installed ([`crate::session`]'s install). The names that the group had
/// declared have their rows still empty, and the caller has the kernel withdraw whatever of the
/// record's items went in, and elaborates the group instead.
#[derive(Debug)]
pub struct Declined(pub String);

/// Where a group's tables stood before it was admitted: what "the group's own" means for its
/// items, globals and reports.
#[derive(Clone, Debug)]
pub struct Before {
    /// the kernel items that the group has brought ([`crate::elab::Table::came_since`])
    pub items: Vec<ItemRef>,
    /// a mark of the elaborator's table: the group's rows are those entered since it
    /// ([`crate::elab::Table::entered_since`])
    pub rows: crate::elab::RowMark,
    pub decls: usize,
    /// of a group that was promised: its row, and the items that came with the promise, in their order
    pub promised: Option<(crate::ast::GlobalId, Vec<antt_terms::syntax::DefId>)>,
}

impl Before {
    fn rows<'t>(&'t self, table: &'t crate::elab::Table) -> &'t [crate::ast::GlobalId] {
        match &self.promised {
            Some((row, _)) => std::slice::from_ref(row),
            None => table.entered_since(self.rows),
        }
    }
}

/// The report of a group that gets a record, encoded for it: per declaration its name, kind,
/// span and notes (each its place, its kind's key and its words) RELATIVE to where the group begins (re-anchored at install: exact, since the
/// group's own text, and which of its nodes stands at which of its tickets, are part of its key), its step counts and peak store bytes (the recording run's — which, for a record another module's run wrote,
/// can differ widely from a run of this file's own: docs/tooling.md, admission order), what was solved late, the dearest calls of tactics and the elaborator's own work
/// with their places relative likewise, its metavariable counters, its auxiliary definitions with nothing printed of them, whether it stands in by its signature, and
/// then its goals, and whether it is an axiom. None of these kinds has errors, obligations or unadmitted dependencies, so none are
/// stored; `depends_on_holes` and `depends_on_axioms` are settled per run by the session's post-pass, never stored.
pub fn encode_reports(decls: &[DeclReport], origin: crate::span::Origin) -> ReportJson {
    // (whoever calls has seen to it that no place lies before the origin)
    let rel = |s: Span| {
        let nowhere = crate::span::Relative::Bytes(0, 0);
        s.relative_to(origin).unwrap_or(nowhere).json()
    };
    ReportJson(keys_sorted(Value::Array(
        decls
            .iter()
            .map(|d| {
                let mut row = json!({
                    "name": d.name,
                    "kind": d.kind.name(),
                    "span": rel(d.span),
                    "steps": [d.steps.elaboration, d.steps.kernel, d.steps.generated],
                    "largest": [d.steps.largest_task.elaboration, d.steps.largest_task.kernel],
                    "toil": [d.steps.toil.elaboration, d.steps.toil.kernel],
                    "phases": d.steps.phases.0,
                    "spent": d.spent.as_ref().map(|s| json!([s.of, s.unfolded])),
                    "late": d.spent.iter().flat_map(|s| &s.solved_late)
                        .map(|(what, at, steps)| json!([what, rel(*at), steps])).collect::<Vec<_>>(),
                    "calls": d.spent.iter().flat_map(|s| &s.tactic_calls)
                        .map(|it| json!([it.tactic, rel(it.at), it.steps, it.gave_the_term])).collect::<Vec<_>>(),
                    "own": d.spent.iter().flat_map(|s| &s.own_work).map(|row| json!([
                        row.doing,
                        row.whose.as_ref().map(|o| json!([o.kind.name(), o.head, o.binder, rel(o.site), o.describe])),
                        row.steps,
                        row.term,
                    ])).collect::<Vec<_>>(),
                    "memory": [
                        d.memory.elaboration_peak_bytes, d.memory.kernel_peak_bytes,
                        d.memory.elaboration_peak_charged_bytes, d.memory.kernel_peak_charged_bytes,
                    ],
                    "metas": [d.counters.metas_created, d.counters.metas_solved],
                    "notes": d.noted.iter().map(|n| json!([rel(n.at), n.kind.key(), n.words()])).collect::<Vec<_>>(),
                    "aux": d.auxiliary.iter().map(|a| json!([&*a.name, a.what, a.ty, a.body])).collect::<Vec<_>>(),
                    // (it stands in by its signature: [`stands_by_its_signature`]; or it is an axiom: [`is_an_axiom`]; else it is admitted)
                    "holed": d.stands_in_with_holes(),
                    "axiom": d.status == Status::Axiom,
                    "goals": d.goals.iter().map(|g| encode_goal(g, &rel)).collect::<Vec<_>>(),
                });
                if d.stands_in_refused() {
                    row["refused"] = true.into();
                }
                row
            })
            .collect(),
    )))
}

/// Whether a declaration is one a record or an artifact carries although it is not admitted: it
/// has holes (or is a member of a `mutual` block that has), stands in by its signature
/// (`--allow-holes`), and all its report holds beyond an admitted one's is the goals of plain
/// holes. (A probe `{! e !}` keeps an error as data, an undetermined implicit an obligation, of the declaration's or under a goal: such
/// a declaration is elaborated again every run.)
pub fn stands_by_its_signature(d: &DeclReport) -> bool {
    d.status == Status::HasHoles
        && d.assumed
        && d.signature == crate::report::Signature::Admitted
        && (d.goals.iter()).all(|g| g.probe.is_none() && g.decides.is_empty())
        && d.obligations.is_empty()
        && d.errors.is_empty()
        && d.depends_on_unadmitted.is_empty()
}

/// What the holes line of a checked file has of `d`, if anything: its report, if it has holes; its name and place, if it stands in with its body refused. (The refusal's words are in no file.)
pub(crate) fn for_the_holes_line(d: &DeclReport) -> Option<DeclReport> {
    let bare = || DeclReport {
        assumed: true,
        signature: crate::report::Signature::Admitted,
        ..DeclReport::new(d.name.clone(), d.kind, d.span, Status::Rejected)
    };
    (stands_by_its_signature(d).then(|| d.clone())).or_else(|| d.stands_in_refused().then(bare))
}

/// Whether a row is one that [`for_the_holes_line`] gives.
pub(crate) fn is_of_the_holes_line(d: &DeclReport) -> bool {
    stands_by_its_signature(d) || (d.stands_in_refused() && d.goals.is_empty())
}

/// Each row of `without`, a file's rows with no body, that stands in refused makes way for the row of its name in `amiss`, which has the refusal. False: one has none.
pub(crate) fn with_their_refusals(without: &mut [DeclReport], amiss: &mut Vec<DeclReport>) -> bool {
    for bare in without.iter_mut().filter(|d| d.stands_in_refused()) {
        let Some(at) = amiss.iter().position(|d| d.name == bare.name) else {
            return false;
        };
        *bare = DeclReport {
            span: bare.span,
            assumed: true,
            ..amiss.remove(at)
        };
    }
    true
}

/// Whether a declaration is an axiom as a record or an artifact carries one: the kernel holds it by its signature alone, and its
/// report holds nothing beyond an admitted one's.
pub fn is_an_axiom(d: &DeclReport) -> bool {
    d.status == Status::Axiom
        && d.assumed
        && d.signature == crate::report::Signature::Admitted
        && d.goals.is_empty()
        && d.obligations.is_empty()
        && d.errors.is_empty()
        && d.depends_on_unadmitted.is_empty()
}

/// Whether a declaration was refused by tactics that found no proof or met a bound of their own, and its report holds nothing else beyond an admitted one's: the refusal that a record
/// keeps.
pub(crate) fn is_refused_by_tactics(d: &DeclReport) -> bool {
    d.status == Status::Rejected
        && d.signature == crate::report::Signature::Admitted
        && !d.errors.is_empty()
        && (d.errors.iter()).all(crate::elab::error::ElabError::a_tactic_found_no_proof)
        && d.goals.is_empty()
        && d.obligations.is_empty()
        && d.depends_on_unadmitted.is_empty()
        && d.unfolding_help.is_none()
}

/// The report of a record that keeps a refusal: `decls` as bytes, a character for each, their tickets counted from the group's first. A place in the text is kept as it is, since words may
/// say its line: then `at`, where the group begins, is kept too. `None`: a place lies outside the group, or the report holds what is not carried.
fn encode_refused(
    decls: &[DeclReport],
    extent: &crate::incr::key::Extent,
    at: [usize; 3],
) -> Option<ReportJson> {
    use crate::span::{Placed, Relative};
    let (extent, written) = (
        extent.clone(),
        std::rc::Rc::new(std::cell::Cell::new(false)),
    );
    let noted = written.clone();
    let moving = move |[start, end]: [u32; 2]| {
        let place = Span { start, end };
        let place = match (place.placed(), place.relative_to(extent.origin())) {
            (Placed::Nowhere, _) => place,
            _ if !extent.holds(place) => return None,
            (_, Some(Relative::Ticket(k))) => Span::ticket(k as usize)?,
            _ => {
                noted.set(true);
                place
            }
        };
        Some([place.start, place.end])
    };
    let mut decls = decls.to_vec();
    for d in &mut decls {
        (d.reused, d.record) = (true, crate::session::RecordUse::NotAsked);
        (d.counters.elab_micros, d.counters.kernel_micros) = (0, 0);
    }
    let bytes = crate::wire::bytes_moving(&decls, Some(Box::new(moving)))?;
    crate::wire::value_of::<Vec<DeclReport>>(&bytes)?;
    Some(ReportJson(keys_sorted(json!({
        "refused": bytes.into_iter().map(char::from).collect::<String>(),
        "at": written.get().then_some(at),
        "room": crate::session::room_for_terms(),
    }))))
}

/// What [`encode_refused`] wrote, for the group that begins at `origin` now, and `at` in the text. `None`: the record keeps no refusal.
pub(crate) fn decode_refused(
    r: &ReportJson,
    origin: crate::span::Origin,
    at: [usize; 3],
) -> Option<Result<Vec<DeclReport>, String>> {
    let bytes = r.0.get("refused")?;
    if !r.0["at"].is_null() && r.0["at"] != json!(at) {
        return Some(Err(
            "the refusal names places in the text, and the group has moved".into(),
        ));
    }
    if r.0["room"].as_u64() < Some(crate::session::room_for_terms()) {
        return Some(Err("the refusal was worded with less room for terms".into()));
    }
    let moving = move |[start, end]: [u32; 2]| {
        let place = match (Span { start, end }).placed() {
            crate::span::Placed::Ticket(k) => crate::span::Relative::Ticket(k).at(origin)?,
            _ => Span { start, end },
        };
        Some([place.start, place.end])
    };
    let read = || {
        let bytes = bytes.as_str()?.chars().map(|c| u8::try_from(c).ok());
        let bytes = bytes.collect::<Option<Vec<u8>>>()?;
        let reports: Vec<DeclReport> = crate::wire::value_moving(&bytes, Some(Box::new(moving)))?;
        (reports.iter().all(is_refused_by_tactics)).then_some(reports)
    };
    Some(read().ok_or_else(|| "its refusal does not read back".to_string()))
}

/// Whether a declaration was PLAINLY SKIPPED, as a checked file keeps one: it was not checked to its end because it mentions names that were not admitted, each of
/// its errors is the plain refusal of such a mention ([`ElabError::of_a_name_that_was_not_admitted`]), and its report holds nothing else beyond an admitted one's. Any other
/// declaration that was not admitted is checked anew in every run: a skip with a goal, an obligation or a note (which may quote another declaration's refusal), or one that needs what is derived from
/// a refused declaration.
pub fn is_plainly_skipped(d: &DeclReport) -> bool {
    let plain = |e: &crate::elab::error::ElabError| {
        (e.name.as_deref()).is_some_and(|name| {
            *e == crate::elab::error::ElabError::of_a_name_that_was_not_admitted(
                e.span, name, e.arena,
            )
        })
    };
    d.status == Status::Skipped
        && !d.assumed
        && !d.errors.is_empty()
        && d.errors.iter().all(plain)
        && d.goals.is_empty()
        && d.obligations.is_empty()
        && d.noted.is_empty()
        && d.auxiliary.is_empty()
        && d.unfolding_help.is_none()
}

/// [`encode_reports`] of declarations that were plainly skipped ([`is_plainly_skipped`]): with how far each one's signature got, and for each of its errors the place, the name and
/// the arena.
pub fn encode_skipped(decls: &[DeclReport], origin: crate::span::Origin) -> ReportJson {
    let ReportJson(Value::Array(mut rows)) = encode_reports(decls, origin) else {
        unreachable!("a list of reports is encoded as a list")
    };
    for (row, d) in rows.iter_mut().zip(decls) {
        let nowhere = crate::span::Relative::Bytes(0, 0);
        let mentions = d.errors.iter().map(|e| {
            let at = e.span.relative_to(origin).unwrap_or(nowhere).json();
            json!([at, e.name.as_deref(), e.arena])
        });
        row["mentions"] = mentions.collect();
        row["signature"] = d.signature.name().into();
    }
    ReportJson(keys_sorted(Value::Array(rows)))
}

/// What [`encode_skipped`] wrote, read as [`decode_reports_over`] reads. Each report that comes out is of a declaration that was plainly skipped.
pub fn decode_skipped_over(
    r: &ReportJson,
    src: &str,
    tickets: usize,
) -> Result<Vec<DeclReport>, String> {
    let fits = |at: Span| at.is_a_place_of(src, tickets);
    decode_skipped(r, decode_reports_over(r, src, tickets)?, &fits)
}

/// [`decode_skipped_over`] where the module's source is not at hand, as [`decode_reports_unplaced`].
pub(crate) fn decode_skipped_unplaced(r: &ReportJson) -> Result<Vec<DeclReport>, String> {
    decode_skipped(r, decode_reports_unplaced(r)?, &|_| true)
}

/// `reports`, which were read from `r` as those of admitted declarations are, with what [`encode_skipped`] put beside them; `fits`: whether a place is one of the module's.
fn decode_skipped(
    r: &ReportJson,
    mut reports: Vec<DeclReport>,
    fits: &dyn Fn(Span) -> bool,
) -> Result<Vec<DeclReport>, String> {
    use crate::report::Signature;
    let rows = r.0.as_array().map_or(&[][..], |rows| rows);
    for (d, row) in reports.iter_mut().zip(rows) {
        let read = || -> Option<(Signature, Vec<crate::elab::error::ElabError>)> {
            let signature = [
                Signature::Admitted,
                Signature::HasHoles,
                Signature::Rejected,
            ]
            .into_iter()
            .find(|s| Some(s.name()) == row.get("signature").and_then(Value::as_str))?;
            let mentions = (row.get("mentions")?.as_array()?.iter()).map(|m| {
                let at = crate::span::Relative::of_json(m.get(0)?)?.at(Default::default())?;
                let arena = u32::try_from(m.get(2)?.as_u64()?).ok()?;
                fits(at).then(|| {
                    Some(
                        crate::elab::error::ElabError::of_a_name_that_was_not_admitted(
                            at,
                            m.get(1)?.as_str()?,
                            arena,
                        ),
                    )
                })?
            });
            Some((signature, mentions.collect::<Option<Vec<_>>>()?))
        };
        let (signature, errors) = read().ok_or("a skipped declaration's report is not in this build's form, or holds a position that is none of the module's source")?;
        (d.signature, d.errors, d.status) = (signature, errors, Status::Rejected);
        let blank = DeclReport::new(String::new(), d.kind, d.span, Status::Rejected);
        *d = std::mem::replace(d, blank).settled();
        if !is_plainly_skipped(d) {
            return Err(format!(
                "`{}` is listed as skipped, and its report is not that of a declaration that was plainly skipped",
                d.name
            ));
        }
    }
    Ok(reports)
}

/// What a run under `--allow-holes` says that a declaration rests on ([`DeclReport::depends_on_holes`], [`DeclReport::depends_on_axioms`]), with what tells the declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Resting {
    pub name: String,
    pub kind: crate::report::DeclKind,
    pub span: Span,
    pub on_holes: Vec<String>,
    pub on_axioms: Vec<String>,
}

/// Of `decls`, the rows of a module that states a hole or rests on one, as a run under `--allow-holes` has just given them: what each rests on that has no body, as one line of JSON. It
/// lists the rows that such a run has of the module on EVERY road, in the report's order: those that are not simply admitted (a hole's, an axiom's), and those under which a hole stands. (A run
/// that made the module from source also has a row for each other admitted declaration; a run that loaded it has not: so those are left out, and the line is the same whichever run makes
/// it.) Empty, and not `[]`, if there is none. No checked file holds this. It is for the module's line in the record of what
/// was judged, under whose deep mark it cannot have moved.
pub(crate) fn encode_resting(decls: &[DeclReport]) -> String {
    // (told from the text's beginning, which every place can be)
    let nowhere = crate::span::Relative::Bytes(0, 0);
    let rows: Vec<Value> = (decls.iter())
        .filter(|d| {
            let simply_admitted = d.status == Status::Admitted && !d.assumed;
            !simply_admitted || !d.depends_on_holes.is_empty()
        })
        .map(|d| {
            let at = d.span.relative_to(Default::default()).unwrap_or(nowhere);
            json!([
                d.name,
                d.kind.name(),
                at.json(),
                d.depends_on_holes,
                d.depends_on_axioms
            ])
        })
        .collect();
    match rows.is_empty() {
        true => String::new(),
        false => Value::Array(rows).to_string(),
    }
}

/// What [`encode_resting`] wrote. Each place is one of the module's, whose source is `src` and which has `tickets` tickets. `None`: it is not in this build's form.
pub(crate) fn decode_resting(line: &str, src: &str, tickets: usize) -> Option<Vec<Resting>> {
    if line.is_empty() {
        return Some(Vec::new());
    }
    let names = |list: &Value| -> Option<Vec<String>> {
        (list.as_array()?.iter())
            .map(|n| Some(n.as_str()?.to_string()))
            .collect()
    };
    let rows: Value = serde_json::from_str(line).ok()?;
    (rows.as_array()?.iter())
        .map(|row| {
            let span = crate::span::Relative::of_json(row.get(2)?)?.at(Default::default())?;
            Some(Resting {
                name: row.get(0)?.as_str()?.to_string(),
                kind: crate::report::DeclKind::from_name(row.get(1)?.as_str()?)?,
                span: Some(span).filter(|at| at.is_a_place_of(src, tickets))?,
                on_holes: names(row.get(3)?)?,
                on_axioms: names(row.get(4)?)?,
            })
        })
        .collect()
}

/// Puts `resting` into `rows`, a module's rows as its line's other strings gave them, and puts all in order: by place, and at one place by `resting`, which has the order of the report that
/// the line was made of. (A host may declare two things at one place.) A declaration that has a row already, by name and place, is told what it rests on: one with a hole can rest on
/// another hole. Any other gets the row that a run gives an admitted declaration of a module which it has loaded for its holes.
pub(crate) fn with_what_they_rest_on(rows: &mut Vec<DeclReport>, resting: Vec<Resting>) {
    // (every line of the record of the runs without `--allow-holes`)
    if resting.is_empty() {
        rows.sort_by_key(|d| d.span.start);
        return;
    }
    // (Of two rows with one name at one place each is met once, in their order.)
    let mut had: crate::hash::Map<(String, Span), std::collections::VecDeque<usize>> =
        Default::default();
    for (at, d) in rows.iter().enumerate() {
        had.entry((d.name.clone(), d.span))
            .or_default()
            .push_back(at);
    }
    // (a row that the list lacks would come after those at its place that the list has; the list of a line that this build wrote lacks none)
    let mut nth = vec![usize::MAX; rows.len()];
    for (n, r) in resting.into_iter().enumerate() {
        let met = (had.get_mut(&(r.name.clone(), r.span))).and_then(|at| at.pop_front());
        let at = met.unwrap_or_else(|| {
            rows.push(DeclReport {
                signature: crate::report::Signature::Admitted,
                reused: true,
                ..DeclReport::new(r.name, r.kind, r.span, Status::Admitted)
            });
            nth.push(n);
            rows.len() - 1
        });
        nth[at] = n;
        (rows[at].depends_on_holes, rows[at].depends_on_axioms) = (r.on_holes, r.on_axioms);
    }
    let mut keyed: Vec<(usize, DeclReport)> = nth.into_iter().zip(rows.drain(..)).collect();
    keyed.sort_by_key(|(n, d)| (d.span.start, *n));
    rows.extend(keyed.into_iter().map(|(_, d)| d));
}

fn encode_shown(s: &crate::report::Shown) -> Value {
    match &s.stated {
        None => json!([s.glued, s.normal, s.cut]),
        Some(stated) => json!([s.glued, s.normal, s.cut, stated]),
    }
}

fn decode_shown(v: &Value) -> Option<crate::report::Shown> {
    let a = v.as_array()?;
    Some(crate::report::Shown {
        glued: a.first()?.as_str()?.to_string(),
        normal: opt_str(a.get(1)?)?,
        cut: a.get(2)?.as_bool()?,
        stated: a.get(3).map_or(Some(None), opt_str)?,
    })
}

/// `null` or a string; `None` for anything else.
fn opt_str(v: &Value) -> Option<Option<String>> {
    match v {
        Value::Null => Some(None),
        Value::String(s) => Some(Some(s.clone())),
        _ => None,
    }
}

/// `null` or what `f` reads; `None` when `f` refuses it.
fn opt<T>(v: &Value, f: impl Fn(&Value) -> Option<T>) -> Option<Option<T>> {
    match v {
        Value::Null => Some(None),
        v => f(v).map(Some),
    }
}

/// A plain hole's goal ([`stands_by_its_signature`]), its position put through `rel`.
fn encode_goal(g: &crate::report::Goal, rel: &dyn Fn(Span) -> Value) -> Value {
    let entry = |e: &crate::report::Entry| {
        let (ty, value) = (e.ty.as_ref(), e.value.as_ref());
        json!([
            e.name,
            e.kind.name(),
            ty.map(encode_shown),
            value.map(encode_shown),
            e.in_scope,
            e.note,
            e.ty_lines,
            e.value_lines,
            e.value_is_spare,
        ])
    };
    let mut o = json!({
        "id": g.id,
        "name": g.name,
        "span": rel(g.span),
        "context": g.context.iter().map(entry).collect::<Vec<_>>(),
        "cofibration": g.cofibration,
        "goal": g.goal.as_ref().map(encode_shown),
        "boundary": g.boundary.iter().map(|f| json!([
            f.face, f.term.as_ref().map(encode_shown), f.is_the_call, f.lines,
        ])).collect::<Vec<_>>(),
        "unreachable": g.unreachable,
        "normal_note": g.normal_note,
        "computed": g.computed,
        "by_shape": (g.by_shape.as_ref())
            .map(|laid| json!([laid.lines, laid.whole, laid.out_of_scope, laid.in_marks])),
        "stated_lines": g.stated_lines,
        "unfolded_lines": g.unfolded_lines,
        "shows": g.shows.iter().map(|h| json!([h.number, h.name, rel(h.at)])).collect::<Vec<_>>(),
        "waiting": g.waiting.iter().map(|w| json!([rel(w.site), w.text])).collect::<Vec<_>>(),
    });
    // (most goals have neither list, and then no key)
    if !(g.opened.is_empty() && g.opened_left_out == 0 && g.records.is_empty()) {
        let opened: Vec<Value> = g.opened.iter().map(entry).collect();
        let record = |r: &crate::report::RecordInScope| {
            let field = |f: &crate::report::FieldLine| {
                let implicit: Vec<Value> = f.implicit.iter().map(binder_json).collect();
                json!([f.labels, encode_shown(&f.ty), implicit])
            };
            let fields: Vec<Value> = r.fields.iter().map(field).collect();
            // (Each path is kept as its length, one digit, and its last label: the labels before that are the first ones of the path before it.)
            let path = |p: &Vec<String>| format!("{}{}", p.len(), p.last().expect("a label"));
            let paths: Vec<String> = r.paths.iter().map(path).collect();
            let paths = (paths, r.paths_are_whole, &r.lent);
            json!([r.variable, r.module, r.record, fields, r.left_out, paths])
        };
        let records: Vec<Value> = g.records.iter().map(record).collect();
        o["beside"] = json!([opened, g.opened_left_out, records]);
    }
    if g.counted {
        o["counted"] = true.into();
    }
    if g.left_blank {
        o["left_blank"] = true.into();
    }
    if !g.unfolding.is_empty() {
        o["unfolding"] = json!(g.unfolding);
    }
    if !g.uses.is_empty() {
        let line = |u: &crate::message::Import| json!([u.path, u.behind_package, u.names]);
        o["uses"] = g.uses.iter().map(line).collect();
    }
    if !g.stated_from.is_empty() {
        o["stated_from"] = json!(g.stated_from);
    }
    if let Some(all) = &g.projections {
        o["projections"] = all.iter().map(|p| json!([p.variable, p.labels])).collect();
    }
    o
}

/// Whether a goal of `reports` ([`encode_reports`]) was only counted.
pub(crate) fn counts_goals(reports: &ReportJson) -> bool {
    fn list(of: &Value) -> impl Iterator<Item = &Value> {
        of.as_array().into_iter().flatten()
    }
    (list(&reports.0).flat_map(|d| list(&d["goals"]))).any(|g| g.get("counted").is_some())
}

fn decode_goal(v: &Value, abs: &dyn Fn(&Value) -> Option<Span>) -> Option<crate::report::Goal> {
    use crate::report::{Entry, EntryKind, Face, Goal};
    let lines = |list: &Value| {
        (list.as_array()?.iter())
            .map(|line| Some(line.as_str()?.to_string()))
            .collect::<Option<Vec<_>>>()
    };
    let nothing = json!([[], 0, []]);
    let beside = v.get("beside").unwrap_or(&nothing);
    let entries = |list: &Value| {
        (list.as_array()?.iter())
            .map(|e| {
                let e = e.as_array()?;
                let kind = e.get(1)?.as_str()?;
                Some(Entry {
                    name: e.first()?.as_str()?.to_string(),
                    kind: [
                        EntryKind::Term,
                        EntryKind::Dim,
                        EntryKind::Cof,
                        EntryKind::Prf,
                        EntryKind::Def,
                    ]
                    .into_iter()
                    .find(|k| k.name() == kind)?,
                    ty: opt(e.get(2)?, decode_shown)?,
                    value: opt(e.get(3)?, decode_shown)?,
                    in_scope: e.get(4)?.as_bool()?,
                    note: opt_str(e.get(5)?)?,
                    ty_lines: opt(e.get(6)?, lines)?,
                    value_lines: opt(e.get(7)?, lines)?,
                    value_is_spare: e.get(8)?.as_bool()?,
                })
            })
            .collect::<Option<Vec<_>>>()
    };
    Some(Goal {
        id: v.get("id")?.as_str()?.to_string(),
        name: opt_str(v.get("name")?)?,
        span: abs(v.get("span")?)?,
        context: entries(v.get("context")?)?,
        opened: entries(beside.get(0)?)?,
        opened_left_out: u32::try_from(beside.get(1)?.as_u64()?).ok()?,
        records: (beside.get(2)?.as_array()?.iter())
            .map(|r| {
                let field = |f: &Value| {
                    Some(crate::report::FieldLine {
                        labels: lines(f.get(0)?)?,
                        ty: decode_shown(f.get(1)?)?,
                        implicit: (f.get(2)?.as_array()?.iter().map(binder_from_json))
                            .collect::<Option<_>>()?,
                    })
                };
                Some(crate::report::RecordInScope {
                    variable: r.get(0)?.as_str()?.into(),
                    module: r.get(1)?.as_str()?.into(),
                    record: r.get(2)?.as_str()?.into(),
                    fields: (r.get(3)?.as_array()?.iter().map(field)).collect::<Option<_>>()?,
                    left_out: u32::try_from(r.get(4)?.as_u64()?).ok()?,
                    paths: (lines(r.get(5)?.get(0)?)?.iter())
                        .scan(Vec::new(), |way: &mut Vec<String>, path| {
                            let (length, label) = path.split_at_checked(1)?;
                            way.truncate(length.parse::<usize>().ok()?.checked_sub(1)?);
                            way.push(label.to_string());
                            Some(way.clone())
                        })
                        .collect(),
                    paths_are_whole: r.get(5)?.get(1)?.as_bool()?,
