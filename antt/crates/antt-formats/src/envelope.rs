// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checked file from outside: lines that begin `--@ `, a body, and the sums that seal them.

use crate::checksum::Xxh64;

/// The format's version: bumped whenever the layout or the meaning of a loaded item
/// changes. Part of the `kernel` line. (Not for a new key in the reports of the holes line, a new word of an `asked` line, or the word `alone` in a limits line: antt alone reads those, and
/// the `kernel` line holds the build too, so no build reads another's.)
/// (37 named two layouts, one after the other. So did 41, within one afternoon. 42: a row of the interface says whether it is an axiom, `"axiom"`. 43: a note of the notes line has its kind. 44: the `--@ warnings` line. 45: the directory behind the items, and its `--@ directory` line. 47: an item of the `--@ warnings` line may have two more entries. 52: the `--@ rests-on` line and the reads that hold it. 53: a module that was not admitted whole has a file, with rows that stand for nothing in the kernel and the `--@ skipped` and `--@ refused` lines. 56: compiled functions are the new compiler of matches'. 62: a word of the `--@ imports-written` line may be a path and a module. 63: a definition's type is written ahead of its body, and the directory says what a definition needs by its statement. 64: the directory lists other modules' types too. 65: a part states what each item rests on, and may leave a body out. 68: a row says whether it is marked `pattern`. 69: so does what a table says of a name. 72: a word of the `--@ imports-written` line may be a path and what it meant among mounts. 73: a derived entry lists `Below.0`. 74: a word of the `--@ imports-written` line may be a child and the library mounted there. 76: or a module that could not be had. 78: a name has `◌` for a hole and no marks of an escape. 80: a `passes` line says whether its row denotes an item or a module. 81: a node's record may be marked as its item's own, and records stand in the order of a walk. 82: a sort's derived entry names `set_by_fields`, `"isSet"`. 83: the interface has no `members`. 84: a derived entry names `discrete_by_fields`, `"discrete"`. 85: a position of a `telescope` may be an instance's, and a row says whether it is marked `instance`. 86: a segment of a name that antt made begins with `@`, and the key `Below.0` is `belows`. 87: the `asked`, `not-had`, `applies` and `covers` lines, and the paths behind a `written` line's `-`. 88: the `tactics` line. 90: `..` under `at` and `taken-at`. 91: `"args:N"` in `determined` is a set of later positions, a bit for each, and a constructor's row has it too. 95: `blocks`, the named blocks of a module. The numbers are given out once each, and a landing never leaves the number at or below what it was.)
pub const FORMAT: u32 = 98;

/// The first line of a cache entry that says "this module is elaborated from source" (no
/// artifact could be written for it at this source hash): `--@ antt-source-only <FORMAT>`, then the kernel
/// and source lines as in an artifact.
pub const SOURCE_ONLY_MARK: &str = "--@ antt-source-only";

/// Which key of `Header::json`'s object gives what each kind of header line states: the line's word behind `--@ `, and the key. Every kind of line that
/// `Header::parse` reads is here, so a reader who holds two objects to one another misses no line. `docs/tooling.md` has the table, and
/// `crates/antt/tests/cli_print_json.rs` holds the files that antt writes, the table and the page to one another.
/// Its order is the order of the lines in a file ([`crate::head::Stated::lines`]).
pub const LINE_KEYS: [(&str, &str); 47] = [
    ("antt-checked", "format"),
    ("seal", "seal"),
    ("antt-source-only", "format"),
    ("kernel", "kernel"),
    ("module", "module"),
    ("library", "library"),
    ("source", "source"),
    ("why", "why"),
    ("part", "part"),
    ("content", "content"),
    ("exports", "tables"),
    ("shows", "sections"),
    ("import", "imports"),
    ("saw", "saw"),
    ("stands", "stands"),
    ("written", "written"),
    ("passes", "passes"),
    ("applies", "applies"),
    ("covers", "covers"),
    ("reaches", "reaches"),
    ("unowned", "unowned"),
    ("over-parts", "over_parts"),
    ("imports-written", "imports_written"),
    ("not-had", "not_had"),
    ("asked", "asked"),
    ("declarations", "declarations"),
    ("limits", "made_under"),
    ("natives", "natives"),
    ("walked", "walked"),
    ("paths", "paths"),
    ("unused", "unused_use"),
    ("warnings", "header_warnings"),
    ("tactics", "tactic_calls"),
    ("handles", "handles"),
    ("holes", "holes"),
    ("axioms", "axioms"),
    ("rests-on", "rests_on"),
    ("skipped", "skipped_declarations"),
    ("refused", "refused_declarations"),
    ("notes", "notes"),
    ("reads", "reads"),
    ("items", "items"),
    ("directory", "sections"),
    ("head", "head"),
    ("interface", "interface"),
    ("digest", "digest"),
    ("body", "sections"),
];

/// The format's number that a cached file states on its first line, a checked file's or a source-only mark's, whichever build and format wrote it. `None`: it is
/// neither, or states no such number. For whoever is refused a file (`Header::parse`) and wants to tell a file of another format from a damaged one without reading the refusal's words.
pub fn stated_format(bytes: &[u8]) -> Option<u32> {
    let line = bytes.split(|&b| b == b'\n').next()?;
    let stated = (line.strip_prefix(b"--@ antt-checked ")).or_else(|| {
        line.strip_prefix(SOURCE_ONLY_MARK.as_bytes())?
            .strip_prefix(b" ")
    })?;
    std::str::from_utf8(stated).ok()?.trim().parse().ok()
}

/// sha256 of some bytes, as `sha256:<hex>`.
pub fn sha256(bytes: &[u8]) -> String {
    let mut h = crate::hash::Sha256::new();
    h.bytes(bytes);
    format!("sha256:{}", h.finish().to_hex())
}

/// A module's CONTENT hash: of all that a reader of the module can see of it, and of nothing else. That is what it
/// shows of its rows and items (`shows`: the list of `shows` as the file holds it, `encode_reads`) and its whole
/// table's hash (`whole_table`: `shallow_exports_hash`), which settles the `pub` view's too. It seals the list in the
/// file, and tells a run whether a module shows what it showed before. (Until format 35 its readers' `--@ import` and
/// `--@ saw` lines recorded it.) It does not move when the file is written again with
/// other lines about other modules or other limits, nor for a comment or a position.
pub fn content_hash(whole_table: &str, shows: &[u8]) -> String {
    let mut h = crate::hash::Sha256::new();
    h.bytes(b"antt-content-2");
    h.bytes(whole_table.as_bytes());
    h.bytes(shows);
    format!("sha256:{}", h.finish().to_hex())
}

/// [`crate::head::Stated::content`] without a part's seal.
pub fn as_the_file_states(content: &str) -> &str {
    content.split_once('+').map_or(content, |it| it.0)
}

/// How many bytes at the end of a file's body region its two lists take, read off its header lines one at a time: what
/// the module shows (`--@ shows`), then its reads (`--@ reads complete`). A line of another kind, or one that states no
/// number, changes nothing.
#[derive(Clone, Copy, Default)]
pub struct Lists {
    pub shows: usize,
    pub reads: usize,
}

impl Lists {
    pub fn note(&mut self, line: &[u8]) {
        let number = |word: Option<&[u8]>| std::str::from_utf8(word?).ok()?.trim().parse().ok();
        if let Some(stated) = line.strip_prefix(b"--@ shows ") {
            self.shows = number(Some(stated)).unwrap_or(self.shows);
        } else if let Some(stated) = line.strip_prefix(b"--@ reads complete ") {
            self.reads = number(stated.split(|&b| b == b' ').nth(1)).unwrap_or(self.reads);
        }
    }

    /// The parts of the body region `body` that the `--@ digest` line covers: what stands before the list of what the
    /// module shows, and what stands after it. (All of it, if the lines claim more than there is.)
    pub fn around_what_is_shown(self, body: &[u8]) -> [&[u8]; 2] {
        let end = body.len().checked_sub(self.reads);
        match end.and_then(|end| Some((end.checked_sub(self.shows)?, end))) {
            Some((from, end)) => [&body[..from], &body[end..]],
            None => [body, &[]],
        }
    }
}

/// Where the line of `bytes` that begins at `pos` ends: behind its newline, or where `bytes` ends if it has none.
pub fn line_end(bytes: &[u8], pos: usize) -> usize {
    // (An interface line is long. Each block is gone through to its end, with no way out in the middle, so that the compiler compares many bytes at once.)
    let without = (bytes[pos..].as_chunks::<64>().0.iter())
        .take_while(|block| !block.iter().fold(false, |found, &b| found | (b == b'\n')))
        .count();
    let from = pos + 64 * without;
    let newline = bytes[from..].iter().position(|&b| b == b'\n');
