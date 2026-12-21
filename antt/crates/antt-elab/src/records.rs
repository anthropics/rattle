// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The per-declaration RECORD STORE: for each module, one PACK file in the cache directory
//! holding a record per declaration group — what elaborating that group produced (its kernel
//! items, its rows in the elaborator's tables, its report), keyed by a hash of the scoped group
//! and the context its elaboration depends on, together with the list of what its elaboration
//! READ — so that a later check of the same file can install a group whose key matches and
//! whose reads still hold instead of elaborating it (docs/parallelism.md "Incrementality";
//! docs/packaging.md §4.3a for the module's checked artifact). This module is the persisted
//! form and its vocabulary; what computes keys and reads, and what installs a record, lives with
//! the elaborator.
//!
//! FORMAT (one file per module, `records/<library>.<module>.decls.oantt`
//! ([`crate::session::Cache::records_path_of`]); a text header, then a binary body; `antt print` lists one):
//!
//! ```text
//! --@ antt-records 10
//! --@ kernel <build id>                   as the artifact's: format, crate version, build stamp
//! --@ module <library>.<module>
//! --@ library <name>
//! --@ generation <g>                      counts the pack's rewrites; a record's MARK is the
//!                                         generation the pack was at when the record was written,
//!                                         or when a reuse of it was last written down
//! --@ records <n>
//! --@ digest xxh64:<hex>                  a checksum of all the file's bytes except this line (XXH64 since
//!                                         format 9: `crate::checksum`)
//! --@ body <n>                            the header's last line: n bytes of body follow
//! "ATR4"; the NAME table — a count, then that many strings (every distinct name a read
//! of this pack mentions); the READ table — a count, then per distinct read its
//! kind (0 scope, 1 interface, 2 body, 5 constructor-name sharing, 6 name taken, 7 module named;
//! 3 and 4 are reserved), its name's index in the name table, and its hash (32 bytes); the
//! record count n
//! again, then n records in the order of their keys, each: key (32 bytes); last hit (uint, the record's mark);
//! reads — a count, then
//! that many indices into the read table; items — one length-prefixed antt_text::binary body
//! holding the group's kernel items; rows — length-prefixed UTF-8 JSON, the group's slice of an
//! artifact's interface object; report — length-prefixed UTF-8 JSON (of a function or a record cut off at an
//! `open` line: the fields that the line opens, each with its name, labels and fixity, or `null`). Integers are unsigned
//! LEB128, a string is its byte length then UTF-8.
//! ```
//!
//! (Format 1 wrote each read inline in its record; a module's groups mostly read the same
//! names, and on the proof-heavy library that prompted the tables they cut the reads' bytes by
//! about four fifths, the packs by about a third. Format 2 had no read
//! kinds 5 and 6. Format 3 had no read kind 7. Until format 8 a term shown in a report carried a fourth part, whether a path's
//! two ends were one term, which only `antt suggest` read. Until format 13 a note in a report was its place and its words, without its kind.
//! Until format 15 a pack held the order in which its module's definitions were admitted.)
//!
//! There is no source hash: records are keyed by content and outlive edits of the file; the
//! kernel build id must match, as for an artifact. A pack that is damaged (digest), of another
//! build or module, or unreadable is treated as EMPTY and said so — a cold cache, never an error
//! that stops a check. A rewrite drops the records whose mark has grown too old
//! ([`KEEP_GENERATIONS`]). A reuse renews the mark only if its own run rewrites the pack; it asks
//! for that itself once the mark is old enough ([`REFRESH_AFTER`]). A run that used some of a
//! pack's records also rewrites it if it holds more than twice as many ([`Pack::overgrown`]).
//!
//! TRUST, as for the artifact (`crate::artifact`, TRUST): a record is a cache entry, and is
//! believed. Its rows and report have the standing
//! the artifact's interface line has, the
//! positions in them held against the file's text before an install uses them
//! (`crate::incr::reuse::decode_reports`, [`Rows::sites_fit`]).
//! Its items are admitted on trust when
//! installed, by the same grant a loaded module's are: the pack is part of what the kernel's
//! admissions rest on, exactly as an artifact is.
//! The digest detects damage, not authorship: signing, which would make a record attributable,
//! is not built for packs any more than for artifacts (what signing would and would not change:
//! docs/parallelism.md, "Signed object files" and the paragraph after it).

#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "the cache's own code: the saved form of records, and the entering of a record's rows into the tables"
)]

use crate::hash::{Map, Set, TextMap};
pub(crate) use antt_bytes::bytes::{Reader, put_bytes, put_str, put_uint};
pub use antt_bytes::reads::{NAME_FREE, NAME_NOT_CARRIED, NAME_TAKEN, Read, ReadKind};
pub use antt_formats::head::ReportJson;
use antt_text::hash::Digest;
use std::sync::Arc;

/// The format's version; part of the header's first line and checked on load.
pub const FORMAT: u32 = 28;

/// The body's first four bytes.
pub const MAGIC: &[u8; 4] = b"ATR4";

/// A record whose mark ([`Record::last_hit`]) says generation `h` is kept by every rewrite up to
/// generation `h + KEEP_GENERATIONS` and dropped by the next.
pub const KEEP_GENERATIONS: u32 = 20;

/// A reuse does not by its mark have the pack rewritten while the mark is at most this many
/// generations behind the generation the pack was loaded at ([`Pack::marks_due`]). A generation is
/// a rewrite, so a run that rewrites nothing ages no record. A reuse that is not written down is
/// forgotten; even so, a record reused while its pack was at generation `g` is kept by every
/// rewrite up to `g + KEEP_GENERATIONS - REFRESH_AFTER` at least, if the rewrite that a due mark
/// asks for succeeds.
pub const REFRESH_AFTER: u32 = KEEP_GENERATIONS / 2;

/// A group's key: the SHA-256 the elaborator computes over the scoped group and the context
/// its elaboration depends on.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RecordKey(pub [u8; 32]);

impl RecordKey {
    pub fn to_hex(&self) -> String {
        Digest(self.0).to_hex()
    }
}

/// A group's kernel items in antt-text's binary form (one body: `antt_text::binary`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ItemBlob(pub Vec<u8>);

/// A group's rows: its slice of a checked artifact's interface object (the JSON the artifact
/// writer produces and its reader enters into the tables).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Rows(pub serde_json::Value);

impl Rows {
    /// The rows a group added: its globals `members` (the elaborator's and the scope checker's
    /// entries — what the group itself entered, in the order given), the derived-definition tables of its data
    /// declarations `datas`, and the `exports` it contributed. Owner
    /// indices are relative to `members`, sites relative to `origin`, where the group begins.
    /// `prefix`: what the module's kernel names begin with. `Err` names a member that was not
    /// admitted (unless the group is a `refused` one that has a record), a site before `origin` (a caller's mistake), or a row
    /// that a reader would refuse.
    pub fn of_group(
        g: &antt_terms::Globals,
        table: &crate::elab::Table,
        scope_globals: &crate::scope::GlobalTable,
        members: &[crate::ast::GlobalId],
        datas: &[antt_terms::syntax::DataId],
        origin: crate::span::Origin,
        prefix: &str,
        refused: bool,
    ) -> Result<Rows, crate::artifact::NotWritten> {
        // (no table: the scope checker works the file's table out again from the names that an install binds, as
        // it does for an elaborated group)
        crate::artifact::interface_of(
            g,
            table,
            scope_globals,
            members,
            datas,
            None,
            origin,
            prefix,
            refused,
        )
        .map(Rows)
    }

    /// Whether every declaration site of the rows, with the group now beginning at `origin`, is
    /// one `holds` accepts: a range of the file's text on character boundaries, or a ticket of its table
    /// ([`crate::artifact::sites_fit`]). An install asks before anything of the record enters the
    /// kernel or a table, so that a record with a misplaced site is declined with nothing half done.
    pub fn sites_fit(
        &self,
        origin: crate::span::Origin,
        holds: &dyn Fn(crate::span::Span) -> bool,
    ) -> Result<(), String> {
        crate::artifact::sites_fit(&self.0, origin, holds)
    }

    /// Whether the first rows are those of the names the group declared ahead, `ahead`, in that order,
    /// each with the name, kind and site of its scope checker's entry
    /// ([`crate::artifact::fits_declared`]; `first`: the tables' length). An install asks before
    /// anything of the record enters the kernel or a table.
    pub fn fit_declared(
        &self,
        scope_globals: &crate::scope::GlobalTable,
        file: crate::scope::FileId,
        origin: crate::span::Origin,
        ahead: &[crate::ast::GlobalId],
        first: usize,
    ) -> Result<(), String> {
        crate::artifact::fits_declared(&self.0, scope_globals, file, origin, ahead, first)
    }

    /// The first kernel item already in `g` that a row, or a table of derived definitions, is for
    /// ([`crate::artifact::stands_for_a_held_item`]). An install asks before anything of the record
    /// enters the kernel or a table.
    pub(crate) fn of_a_held_item(&self, g: &antt_terms::Globals) -> Option<&str> {
        crate::artifact::stands_for_a_held_item(&self.0, g)
    }

    /// The scope checker's name of every global the rows hold, in their order.
    pub fn names(&self) -> Vec<&str> {
        (self.0.get("globals").and_then(serde_json::Value::as_array))
            .map(|globals| {
                // (a record's field is `f` to the scope checker and `R.f` in the elaborator's table)
                (globals.iter())
                    .filter_map(|g| g.get("scope_name").or_else(|| g.get("name"))?.as_str())
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Enter the rows into the tables of a session in which the group's kernel items are
    /// already installed under `module`'s prefix, the group now beginning at `origin`: the
    /// elaborator's and scope checker's globals (the first of them fill `declared`, the cells of the
    /// names the group declared ahead, in that order; the rest are appended — `Entered` says which),
    /// `Table::fields`, `Table::derived`, and the group's
    /// export set. On `Err` the tables are as they were before the call, and the cells come back
    /// empty. What it does NOT do, and an install must: bind the entered names in the scoper for
    /// the file's later groups (private ones included), and restore `Table::data_sigs` for the
    /// group's data declarations (antt-text's decoder returns the signatures), so that the
    /// module's own artifact can still be written. The entered SITES are re-based by `origin` and exact as
    /// long as the group's own text is unchanged — which a key that covers that text, as the
    /// reuse rule's does, guarantees.
    pub fn enter(
        &self,
        g: &antt_terms::Globals,
        table: &mut crate::elab::Table,
        scope_globals: &mut crate::scope::GlobalTable,
        file: crate::scope::FileId,
        module: &str,
        origin: crate::span::Origin,
        declared: Vec<crate::elab::Unfilled>,
        index: &mut crate::incr::NameIndex,
        refused: bool,
    ) -> Result<Entered, (String, Vec<crate::elab::Unfilled>)> {
        let (mark, scope_first) = (table.mark(), scope_globals.len());
        let mut declared: std::collections::VecDeque<_> = declared.into();
        // what the reader inserts into the three maps is logged, not copied: a refusal is taken
        // back insert by insert, and a success costs only the log, an entry per map insert
        let mut undo = crate::artifact::Undo::default();
        // (the rows of a `refused` group stand for nothing in the kernel, and no other record has such a row)
        let amiss = |row: &serde_json::Value| crate::artifact::stands_for_nothing(row) != refused;
        if (self.0["globals"].as_array()).is_some_and(|rows| rows.iter().any(amiss)) {
            let why = "a row of the record stands for nothing in the kernel, or one of a refusal's for something";
            return Err((why.to_string(), declared.into()));
        }
        match crate::artifact::enter_tables(
            g,
            &self.0,
            table,
            scope_globals,
            file,
            module,
            origin,
            &mut declared,
            Some(&mut undo),
            index,
            &|_| None,
            (None, None, false, None),
        ) {
            Ok(exports) => Ok(Entered {
                rows: table.entered_since(mark).to_vec(),
                exports,
            }),
            Err(e) => {
                // (those filled, oldest first, then those it had not come to)
                let mut cells = table.roll_back(mark);
                cells.extend(declared);
                scope_globals.cut_back(scope_first);
                undo.rollback(table, scope_globals);
                Err((e, cells))
            }
        }
    }
}

/// What [`Rows::enter`] entered: the rows of both tables, in the order it entered them, and the
/// export set the group declared.
#[derive(Debug)]
pub struct Entered {
    pub rows: Vec<crate::ast::GlobalId>,
    pub exports: crate::scope::ModuleExports,
}

impl Entered {
    /// The ids entered, in the order they were entered.
    pub fn ids(&self) -> impl Iterator<Item = crate::ast::GlobalId> + '_ {
        self.rows.iter().copied()
    }

    /// (scope checker's name, id) for every global entered, in the order they were entered: what an
    /// install matches against the scoped group's declared tokens to bind them in the scoper.
    pub fn names<'t>(
        &self,
        scope_globals: &'t crate::scope::GlobalTable,
    ) -> Vec<(&'t str, crate::ast::GlobalId)> {
        self.ids()
            .map(|g| (scope_globals.get(g).name.as_str(), g))
            .collect()
    }
}

/// One group's record.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Record {
    pub key: RecordKey,
    pub reads: Arc<[Read]>,
    pub items: ItemBlob,
    pub rows: Rows,
    pub report: ReportJson,
    /// The record's MARK: the generation the pack was at (as loaded) when the record was written,
    /// or when a reuse of it was last written down. A reuse moves it in memory ([`Pack::get`]);
    /// that is written down only if the run rewrites the pack ([`REFRESH_AFTER`]).
    pub last_hit: u32,
}

/// One module's records.
#[derive(Debug)]
pub struct Pack {
    module: String,
    library: String,
    /// the generation the pack was loaded at; [`Pack::save`] writes `generation + 1`
    generation: u32,
    records: Vec<Record>,
    index: Map<RecordKey, usize>,
    /// the records this run installed or made ([`Pack::overgrown`])
    used: Set<RecordKey>,
    /// the records this run made
    made: Set<RecordKey>,
    /// a record was taken to be reused this run ([`Pack::get`]) whose mark was more than
    /// [`REFRESH_AFTER`] generations old
    marks_due: bool,
    /// how many records of earlier runs the pack was given: those that it was read with, and those that were lent to it. What the run
    /// makes, replaces or drops does not move it
    given: usize,
    /// the records that a pack in a directory below the cache has lent ([`Pack::borrow_from`]) and that this run has not used: they are never saved
    lent: Set<RecordKey>,
}

impl Pack {
    /// A pack with no records.
    pub fn empty(module: &str, library: &str) -> Pack {
        Pack {
            module: module.to_string(),
            library: library.to_string(),
            generation: 0,
            records: Vec::new(),
            index: Map::new(),
            used: Set::default(),
            made: Set::default(),
            marks_due: false,
            given: 0,
            lent: Set::default(),
        }
    }

    /// A pack of the same module and library with no records.
    pub(crate) fn emptied(&self) -> Pack {
        Pack::empty(&self.module, &self.library)
    }

    /// Whether this run has made the record under `key`.
    pub(crate) fn made_now(&self, key: &RecordKey) -> bool {
        self.made.contains(key)
    }

    /// Its module and library, and the keys of the records that this run has made.
    pub(crate) fn made(&self) -> ([String; 2], Vec<RecordKey>) {
        let of = [self.module.clone(), self.library.clone()];
        (of, self.made.sorted().copied().collect())
    }

    pub fn module(&self) -> &str {
        &self.module
    }
    pub fn generation(&self) -> u32 {
        self.generation
    }
    pub fn len(&self) -> usize {
        self.records.len()
    }
    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }
    pub fn records(&self) -> &[Record] {
        &self.records
    }
    /// How many records of earlier runs the pack was given.
    pub(crate) fn given(&self) -> usize {
        self.given
    }

    /// The pack at `path` for `module`, or an empty one together with WHY when there is no
    /// usable pack there (no file; damaged; another build's or module's; unreadable).
    pub fn read(path: &std::path::Path, module: &str, library: &str) -> (Pack, Option<String>) {
        Pack::of_a_read(std::fs::read(path), module, library)
    }

    /// [`Pack::read`], of what the read of the file gave.
    pub(crate) fn of_a_read(
        read: std::io::Result<Vec<u8>>,
        module: &str,
        library: &str,
    ) -> (Pack, Option<String>) {
        let bytes = match read {
            Ok(b) => b,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return (Pack::empty(module, library), Some("no record pack".into()));
            }
            Err(e) => {
                return (
                    Pack::empty(module, library),
                    Some(format!("record pack unreadable: {e}")),
                );
            }
        };
        match Pack::of_bytes(&bytes, module, library) {
            Ok(p) => (p, None),
            Err(why) => (
                Pack::empty(module, library),
                Some(format!("record pack unusable: {why}")),
            ),
        }
    }

    /// The pack `bytes` are, if they are undamaged, this build wrote them, and they are of `module` and `library`; else why not.
    /// (The header first: another build's or module's pack is refused before its body is read.)
    fn of_bytes(bytes: &[u8], module: &str, library: &str) -> Result<Pack, String> {
        let h = PackHeader::parse(bytes)?;
        let build = crate::artifact::kernel_id();
        if h.kernel != build {
            return Err(format!(
                "written by build {}; this build is {build}",
                h.kernel
            ));
        }
        if h.module != module || h.library != library {
            return Err(format!(
                "a pack of module {} (library {}), not {module} (library {library})",
                h.module, h.library
            ));
        }
        Pack::decode_body(bytes, &h)
    }

    /// Take `other`'s records into this pack, for this run alone: `other` is the module's pack in a directory below the cache, which is
    /// read and never written. Where both hold a record under one key, this pack's stands. A record that the run installs becomes this pack's
    /// ([`Pack::keep_as`]); the others are not saved.
    pub(crate) fn borrow_from(&mut self, other: Pack) {
        for mut r in other.records {
            if self.index.contains_key(&r.key) {
                continue;
            }
            r.last_hit = self.generation;
            self.index.insert(r.key, self.records.len());
            self.lent.insert(r.key);
            self.given += 1;
            self.records.push(r);
        }
    }

    /// Whether the record under `key` is one that a pack below has lent, and that the run has not installed yet.
    pub(crate) fn is_lent(&self, key: &RecordKey) -> bool {
        self.lent.contains(key)
    }

    /// The record under `found` has been installed. If a pack below lent it, it is this pack's from now on, under `own`, the key that this run gives its group; and the answer is
    /// `true`: the pack is to be written. (A record of this pack's own stays under its key, whichever kind of run made it.)
    pub(crate) fn keep_as(&mut self, found: &RecordKey, own: RecordKey) -> bool {
        if !self.lent.remove(found) {
            return false;
        }
        if let Some(i) = self.index.remove(found) {
            self.records[i].key = own;
            self.index.insert(own, i);
        }
        if self.used.remove(found) {
            self.used.insert(own);
        }
        true
    }

    /// (tests) The records that this run installed or made, as a pack's bytes, read back before they are returned.
    #[cfg(test)]
    pub(crate) fn of_this_run(&self) -> Result<Vec<u8>, String> {
        let mut left = self.emptied();
        (self.used.sorted()).for_each(|key| left.put(self.records[self.index[key]].clone()));
        let bytes = left.encode();
        let same = Pack::decode(&bytes)?.0.records == left.records;
        same.then_some(bytes).ok_or("other records".to_string())
    }

    /// The record under `key`, if any, to be reused: its mark is moved to this generation, and
    /// [`Pack::marks_due`] remembers if it was old.
    pub fn get(&mut self, key: &RecordKey) -> Option<&Record> {
        let i = *self.index.get(key)?;
        let age = self.generation.saturating_sub(self.records[i].last_hit);
        self.marks_due |= age > REFRESH_AFTER;
        self.records[i].last_hit = self.generation;
        Some(&self.records[i])
    }

    /// [`Pack::get`], with the record moved out, so that the caller can read it while it borrows the
    /// pack's owner mutably. Until [`Pack::take_back`] the pack holds an empty record under the key:
    /// read, encode or save none of the pack's records before then.
    pub(crate) fn lend(&mut self, key: &RecordKey) -> Option<Record> {
        let kept = Record {
            reads: Arc::new([]),
            items: ItemBlob(Vec::new()),
            rows: Rows(serde_json::Value::Null),
            report: ReportJson(serde_json::Value::Null),
            ..*self.get(key)?
        };
        Some(std::mem::replace(&mut self.records[self.index[key]], kept))
    }

    /// Puts a record that [`Pack::lend`] moved out in its place again.
    pub(crate) fn take_back(&mut self, record: Record) {
        let i = self.index[&record.key];
        self.records[i] = record;
    }

    /// Whether the marks that this run moved are worth a rewrite by themselves: one of them was
    /// more than [`REFRESH_AFTER`] generations old.
    pub fn marks_due(&self) -> bool {
        self.marks_due
    }

    /// Whether most of the pack is dead weight to this run: the run installed or made some records,
    /// and the pack holds more than twice as many of its own (what a pack below has lent does not
    /// count). Such a pack is rewritten though nothing else asks for it. The rewrite advances the
    /// generation, so the records that nobody uses grow old
    /// and are dropped; while they are there, every run that opens the pack reads, hashes and
    /// decodes them all. (Under the older rule, by which every run that reused a record rewrote
    /// the pack, they aged of themselves.)
    ///
    /// If the rest is not dead, but belongs to other sets of records that runs use in turn, nothing
    /// is dropped and every run rewrites, as under the older rule: so with three to twenty sets in
    /// all, of one size, that share nothing. (From eleven on a due mark asks for it too.)
    ///
    /// A run for which this holds installed or made a record, so it is one that the older rule had
    /// rewrite the pack, too.
    pub fn overgrown(&self) -> bool {
        !self.used.is_empty() && self.records.len() - self.lent.len() > 2 * self.used.len()
    }

    /// The record under `key` without marking it.
    pub fn peek(&self, key: &RecordKey) -> Option<&Record> {
        self.index.get(key).map(|&i| &self.records[i])
    }

    /// Drop the record under `key`, if any (a record whose install went wrong part-way: a check
    /// that reads what this one saves elaborates the group and records it afresh).
    pub fn remove(&mut self, key: &RecordKey) {
        self.used.remove(key);
        self.made.remove(key);
        self.lent.remove(key);
        if let Some(i) = self.index.remove(key) {
            self.records.swap_remove(i);
            if let Some(moved) = self.records.get(i) {
                self.index.insert(moved.key, i);
            }
        }
    }

    /// Enter `record` (replacing one with the same key), hit in this generation.
    pub fn put(&mut self, mut record: Record) {
        self.lent.remove(&record.key);
        record.last_hit = self.generation;
        self.used.insert(record.key);
        self.made.insert(record.key);
        match self.index.get(&record.key) {
            Some(&i) => self.records[i] = record,
            None => {
                self.index.insert(record.key, self.records.len());
                self.records.push(record);
            }
        }
    }

    /// The record under `key` has been installed in place of elaborating its group.
    pub fn installed(&mut self, key: &RecordKey) {
        self.used.insert(*key);
    }

    /// Write the pack to `path` as generation `generation + 1`, dropping the records whose mark is
    /// too old for it ([`KEEP_GENERATIONS`]), through a temporary file of
    /// this call's own, renamed into place (`crate::atomic_write::write_atomic`; two processes
    /// saving at once: each writes a whole file, the later rename wins). The pack takes the new
    /// generation only if the write succeeded; returns how many bytes it wrote. A write that failed
    /// has still dropped those records from the pack; saved again unchanged, it writes the same
    /// bytes.
    pub fn save(&mut self, path: &std::path::Path) -> std::io::Result<usize> {
        self.save_by(|bytes| {
            if let Some(dir) = path.parent() {
                std::fs::create_dir_all(dir)?;
            }
            crate::atomic_write::write_atomic(path, bytes)
        })
    }

    /// [`Pack::save`] with the file's bytes given to `put`, whose success is the write's.
    pub fn save_by(
        &mut self,
        put: impl FnOnce(&[u8]) -> std::io::Result<()>,
    ) -> std::io::Result<usize> {
        if self.module.contains('\n') || self.library.contains('\n') {
            return Err(std::io::Error::other(
                "a module or library name with a line break",
            ));
        }
        let generation = self
            .generation
            .checked_add(1)
            .ok_or_else(|| std::io::Error::other("generation counter exhausted"))?;
        let oldest = generation.saturating_sub(KEEP_GENERATIONS);
        let lent = std::mem::take(&mut self.lent);
        (self.records).retain(|r| r.last_hit >= oldest && !lent.contains(&r.key));
        self.records.sort_by_key(|r| r.key);
        self.index = (self.records.iter().enumerate())
            .map(|(i, r)| (r.key, i))
            .collect();
        let loaded_at = std::mem::replace(&mut self.generation, generation);
        let bytes = self.encode();
        // An install admits a record's items as the pack hands them
        // back under its key, so no file is written that does not parse back to these records.
        let read_back = Pack::decode(&bytes).and_then(|(back, _)| {
            let same = back.generation == self.generation && back.records == self.records;
            same.then_some(())
                .ok_or_else(|| "other records".to_string())
        });
        let written = match read_back {
            Ok(()) => put(&bytes),
            Err(what) => Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("the pack does not read back as the records it was made from ({what})"),
            )),
        };
        if let Err(why) = written {
            self.generation = loaded_at;
            return Err(why);
        }
        self.marks_due = false;
        Ok(bytes.len())
    }

    // ------------------------------------------------------------------------ encoding

    /// The whole file's bytes at the current generation, under this build's id.
    pub fn encode(&self) -> Vec<u8> {
        let records = &self.records;
        // the tables first: every distinct NAME once, then every distinct READ once as (tag, name
        // index, hash) — most reads of a module recur in most of its groups —, then the records,
        // each listing its reads as indices into the read table
        fn intern<'a>(
            names: &mut Vec<&'a str>,
            ix: &mut TextMap<&'a str, usize>,
            n: &'a str,
        ) -> usize {
            *ix.entry(n).or_insert_with(|| {
                names.push(n);
                names.len() - 1
            })
        }
        let mut names: Vec<&str> = Vec::new();
        let mut name_ix: TextMap<&str, usize> = TextMap::default();
        let mut reads: Vec<(u8, usize, &Digest)> = Vec::new();
        let mut read_ix: TextMap<&Read, usize> = TextMap::default();
        // (nearly always a name recurs behind the same `Arc`, and then its text is not hashed)
        let mut by_address: Map<(usize, ReadKind), usize> = Map::default();
        let mut per_record: Vec<Vec<usize>> = Vec::with_capacity(records.len());
        for r in records {
            let mut ixs = Vec::with_capacity(r.reads.len());
            for rd in &*r.reads {
                let address = (rd.name.as_ptr().addr(), rd.kind);
                let known = by_address.get(&address).copied();
                let ix = known
                    .filter(|&ix| *reads[ix].2 == rd.hash)
                    .unwrap_or_else(|| {
                        let ix = *read_ix.entry(rd).or_insert_with(|| {
                            let n = intern(&mut names, &mut name_ix, &rd.name);
                            reads.push((rd.kind.tag(), n, &rd.hash));
                            reads.len() - 1
                        });
                        by_address.insert(address, ix);
                        ix
                    });
                ixs.push(ix);
            }
            per_record.push(ixs);
        }
        let mut body: Vec<u8> = Vec::new();
        body.extend_from_slice(MAGIC);
        put_uint(&mut body, names.len() as u64);
        for n in &names {
            put_str(&mut body, n);
        }
        put_uint(&mut body, reads.len() as u64);
        for (tag, n, hash) in &reads {
            body.push(*tag);
            put_uint(&mut body, *n as u64);
            body.extend_from_slice(&hash.0);
        }
        put_uint(&mut body, records.len() as u64);
        for (r, ixs) in records.iter().zip(&per_record) {
            body.extend_from_slice(&r.key.0);
            put_uint(&mut body, u64::from(r.last_hit));
            put_uint(&mut body, ixs.len() as u64);
            for ix in ixs {
                put_uint(&mut body, *ix as u64);
            }
            put_bytes(&mut body, &r.items.0);
            put_str(&mut body, &r.rows.0.to_string());
            put_str(&mut body, &r.report.0.to_string());
        }
        let mut head = format!(
            "--@ antt-records {FORMAT}\n--@ kernel {}\n--@ module {}\n--@ library {}\n--@ generation {}\n--@ records {}\n",
            crate::artifact::kernel_id(),
            self.module,
            self.library,
            self.generation,
            records.len()
        );
        // the digest is the checksum streamed over the header so far, the body-length line and the
        // body, and is written as the last header line before the `--@ body` line; artifact.rs's
        // `digest_of` skips that one line when checking
        let tail = format!("--@ body {}\n", body.len());
        let mut h = crate::checksum::Xxh64::new();
        h.update(head.as_bytes());
        h.update(tail.as_bytes());
        h.update(&body);
        let digest = crate::artifact::written(h);
        head.push_str(&format!("--@ digest {digest}\n"));
        let mut out = Vec::with_capacity(head.len() + tail.len() + body.len());
        out.extend_from_slice(head.as_bytes());
        out.extend_from_slice(tail.as_bytes());
        out.extend_from_slice(&body);
        out
    }

    /// Parse a whole file of this FORMAT, whichever build wrote it: the pack and the build id its
    /// header names ([`Pack::read`] is what also requires this build and a given module, and
    /// refuses another build's pack before reading its body).
    pub(crate) fn decode(bytes: &[u8]) -> Result<(Pack, String), String> {
        let h = PackHeader::parse(bytes)?;
        let pack = Pack::decode_body(bytes, &h)?;
        Ok((pack, h.kernel))
    }

    /// The records after a parsed header.
    fn decode_body(bytes: &[u8], h: &PackHeader) -> Result<Pack, String> {
        let damaged = |e: String| format!("damaged: {e}");
        let mut r = Reader {
            bytes,
            pos: h.body_start,
        };
        if r.take(4).map_err(damaged)? != MAGIC {
            return Err(damaged(
                "the body does not start with the record magic".into(),
            ));
        }
        // the name table, then the read table (preallocation capped, as for the records below: a
        // count is only a claim until the bytes bear it out)
        let tables = (|| -> Result<Vec<Read>, String> {
            let nnames = r.uint()? as usize;
            let mut names: Vec<Arc<str>> =
                Vec::with_capacity(nnames.min(bytes.len() - r.pos).min(1 << 16));
            for _ in 0..nnames {
                names.push(r.str()?.into());
            }
            let nreads = r.uint()? as usize;
            let mut reads: Vec<Read> =
                Vec::with_capacity(nreads.min((bytes.len() - r.pos) / 34).min(1 << 16));
            for _ in 0..nreads {
                let tag = r.take(1)?[0];
                let kind =
                    ReadKind::of_tag(tag).ok_or_else(|| format!("an unknown read kind {tag}"))?;
                let n = r.uint()? as usize;
                let name = names
                    .get(n)
                    .ok_or_else(|| {
                        format!("a read refers to name {n} but the name table has {nnames} entries")
                    })?
                    .clone();
                let hash = Digest(r.hash()?);
                reads.push(Read { kind, name, hash });
            }
            Ok(reads)
        })()
        .map_err(damaged)?;
        let n = r.uint().map_err(damaged)? as usize;
        if n != h.count {
            return Err(damaged(format!(
                "the header says {} records, the body's count says {n}",
                h.count
            )));
        }
        // (capacities are bounded by what the bytes can actually hold, not by the counts they claim)
        let mut records = Vec::with_capacity(n.min(bytes.len() / 40));
        for _ in 0..n {
            let rec = (|| -> Result<Record, String> {
                let key = RecordKey(r.hash()?);
                let last_hit = u32::try_from(r.uint()?)
                    .ok()
                    .filter(|hit| *hit <= h.generation)
                    .ok_or("a record last used after the pack's own generation")?;
                let nreads = r.uint()? as usize;
                let mut reads = Vec::with_capacity(nreads.min(bytes.len() - r.pos).min(1 << 16));
                for _ in 0..nreads {
                    let ix = r.uint()? as usize;
                    reads.push(
                        tables
                            .get(ix)
                            .ok_or_else(|| {
                                format!(
                                    "a record refers to read {ix} but the read table has {} entries",
                                    tables.len()
                                )
                            })?
                            .clone(),
                    );
                }
                let items = ItemBlob(r.bytes()?.to_vec());
                let rows = Rows(
                    serde_json::from_str(r.str()?)
                        .map_err(|e| format!("a record's rows are not JSON: {e}"))?,
                );
                let report = ReportJson(
                    serde_json::from_str(r.str()?)
                        .map_err(|e| format!("a record's report is not JSON: {e}"))?,
                );
                Ok(Record {
                    key,
                    reads: reads.into(),
                    items,
                    rows,
                    report,
                    last_hit,
                })
            })()
            .map_err(damaged)?;
            records.push(rec);
        }
        if r.pos != bytes.len() {
            return Err(damaged(format!(
                "{} stray byte(s) after the last record",
                bytes.len() - r.pos
            )));
        }
        let mut index = Map::with_capacity(records.len());
        for (i, rec) in records.iter().enumerate() {
            if index.insert(rec.key, i).is_some() {
                return Err(damaged(format!(
                    "two records under key {}",
                    rec.key.to_hex()
                )));
            }
        }
        Ok(Pack {
            module: h.module.clone(),
            library: h.library.clone(),
            generation: h.generation,
            given: records.len(),
            records,
            index,
            used: Set::default(),
            made: Set::default(),
            marks_due: false,
            lent: Set::default(),
        })
    }
}

/// (tests) The packs that an entry is handed as bytes (`Entry::open_recording`): what earlier runs' [`Pack::of_this_run`] gave.
#[cfg(test)]
pub(crate) struct Pool(Vec<Pack>);

#[cfg(test)]
impl Pool {
    /// Panics at bytes that are no pack.
    pub(crate) fn of(earlier: &[&[u8]]) -> Pool {
        let read = |bytes: &&[u8]| Pack::decode(bytes).expect("a pack").0;
        Pool(earlier.iter().map(read).collect())
    }

    /// The records of `module`, taken out of the pool. Of two under one key, the earlier in the list stands.
    pub(crate) fn take(&mut self, module: &str) -> Pack {
        let mut joined = Pack::empty(module, "");
        (self.0.extract_if(.., |p| p.module == module)).for_each(|p| joined.borrow_from(p));
        joined
    }
}

/// A pack's header.
struct PackHeader {
    kernel: String,
    module: String,
    library: String,
    generation: u32,
    count: usize,
    body_start: usize,
}

impl PackHeader {
    /// The header of `bytes`, checked against the body's length and the digest.
    fn parse(bytes: &[u8]) -> Result<PackHeader, String> {
