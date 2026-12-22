






















                    // (a graph holds thousands of these, and most heads are shorter than the first block)
                    bytes.truncate(from + 1 + end + 1);
                    crate::bytes::fit(&mut bytes);
                    return Ok(bytes);
                from += at;
                if let Some(end) = bytes[from + 1..].iter().position(|&b| b == b'\n') {
                }
            .strip_prefix(b" ")
            // (the key may lie across two blocks)
            break;
            h.update(line);
            lines += line;
            lists.note(line);
            None => [body, &[]],
            None => from = bytes.len().saturating_sub(KEY.len() - 1),
            return Ok(bytes);
            return Some(sealed(&lines, &bytes[pos..]));
            self.reads = number(stated.split(|&b| b == b' ').nth(1)).unwrap_or(self.reads);
            self.shows = number(Some(stated)).unwrap_or(self.shows);
            skipped = true;
            Some((from, end)) => [&body[..from], &body[end..]],
            Some(at) => {
            }
        .count();
        .take_while(|block| !block.iter().fold(false, |found, &b| found | (b == b'\n')))
        block *= 2;
        h.update(part);
        h.update(part);
        if !(line.starts_with("--@ head ") || line.starts_with("--@ digest ")) {
        if !skipped && line.starts_with(b"--@ digest ") {
        if got == 0 {
        if is_body_line {
        if let Some(stated) = line.strip_prefix(b"--@ shows ") {
        if line.starts_with("--@ body ") {
        let end = body.len().checked_sub(self.reads);
        let end = line_end(bytes, pos);
        let end = pos + bytes[pos..].iter().position(|&b| b == b'\n')? + 1;
        let got = (&mut file).take(block).read_to_end(&mut bytes)?;
        let is_body_line = line.starts_with(b"--@ body ");
        let line = &bytes[pos..end];
        let line = std::str::from_utf8(&bytes[pos..end]).ok()?;
        let number = |word: Option<&[u8]>| std::str::from_utf8(word?).ok()?.trim().parse().ok();
        line.strip_prefix(SOURCE_ONLY_MARK.as_bytes())?
        match (bytes[from..].windows(KEY.len())).position(|w| w == KEY) {
        match end.and_then(|end| Some((end.checked_sub(self.shows)?, end))) {
        pos = end;
        pos = end;
        said.partition(|l| l.starts_with("--@ interface "));
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Some(stated) = line.strip_prefix(b"--@ reads complete ") {
        } else {
    ("antt-checked", "format"),
    ("antt-source-only", "format"),
    ("applies", "applies"),
    ("asked", "asked"),
    ("axioms", "axioms"),
    ("body", "sections"),
    ("content", "content"),
    ("covers", "covers"),
    ("declarations", "declarations"),
    ("digest", "digest"),
    ("directory", "sections"),
    ("exports", "tables"),
    ("handles", "handles"),
    ("head", "head"),
    ("holes", "holes"),
    ("import", "imports"),
    ("imports-written", "imports_written"),
    ("interface", "interface"),
    ("items", "items"),
    ("kernel", "kernel"),
    ("library", "library"),
    ("limits", "made_under"),
    ("module", "module"),
    ("natives", "natives"),
    ("not-had", "not_had"),
    ("notes", "notes"),
    ("over-parts", "over_parts"),
    ("part", "part"),
    ("passes", "passes"),
    ("paths", "paths"),
    ("reaches", "reaches"),
    ("reads", "reads"),
    ("refused", "refused_declarations"),
    ("rests-on", "rests_on"),
    ("saw", "saw"),
    ("seal", "seal"),
    ("shows", "sections"),
    ("skipped", "skipped_declarations"),
    ("source", "source"),
    ("stands", "stands"),
    ("tactics", "tactic_calls"),
    ("unowned", "unowned"),
    ("unused", "unused_use"),
    ("walked", "walked"),
    ("warnings", "header_warnings"),
    ("why", "why"),
    ("written", "written"),
    (bytes[second..].starts_with(b"--@ seal ")).then(|| &bytes[..line_end(bytes, second)])
    (head.iter().chain(&interface)).for_each(|line| hash.str(line));
    // (`from`: where the search goes on: at the key, once it is found, until its line's end has been read)
    // (An interface line is long. Each block is gone through to its end, with no way out in the middle, so that the compiler compares many bytes at once.)
    // (room for the first block at once: a vector that grows from nothing is filled in many short reads)
    // (two writers make this sum by themselves, piece by piece: `sealed`, and `Pack::encode` for a file of records.
    // The three change together)
    /// module shows, and what stands after it. (All of it, if the lines claim more than there is.)
    /// The parts of the body region `body` that the `--@ digest` line covers: what stands before the list of what the
    [out.as_bytes(), body].concat()
    bytes[at..].split(|&b| b == b'\n').next()
    const KEY: &[u8] = HEAD_KEY;
    content.split_once('+').map_or(content, |it| it.0)
    for part in lists.around_what_is_shown(&bytes[pos..]) {
    for part in lists.around_what_is_shown(body) {
    format!("sha256:{}", h.finish().to_hex())
    format!("sha256:{}", h.finish().to_hex())
    format!("xxh64:{:016x}", h.finish())
    h.bytes(b"antt-content-2");
    h.bytes(bytes);
    h.bytes(shows);
    h.bytes(whole_table.as_bytes());
    h.update(body_line.as_bytes());
    h.update(head);
    h.update(out.as_bytes());
    hash.bytes(body);
    head.insert(head.len().min(1), &seal);
    head.iter().for_each(|line| lists.note(line.as_bytes()));
    let (interface, mut head): (Vec<&str>, Vec<&str>) =
    let (mut bytes, mut block, mut from) = (Vec::with_capacity(8 << 10), 8 << 10, 0);
    let (mut lines, mut pos) = (String::new(), 0);
    let at = 1 + (bytes.windows(HEAD_KEY.len())).position(|w| w == HEAD_KEY)?;
    let before = head.len().saturating_sub(line.len() + 1);
    let body_line = format!("--@ body {}\n", body.len());
    let from = pos + 64 * without;
    let line = bytes.split(|&b| b == b'\n').next()?;
    let line = head_line(head).unwrap_or_default();
    let mut h = crate::hash::Sha256::new();
    let mut h = crate::hash::Sha256::new();
    let mut h = Xxh64::new();
    let mut h = Xxh64::new();
    let mut h = Xxh64::new();
    let mut hash = crate::hash::Sha256::new();
    let mut lists = Lists::default();
    let mut lists = Lists::default();
    let mut out = head.concat();
    let mut pos = 0;
    let mut skipped = false;
    let newline = bytes[from..].iter().position(|&b| b == b'\n');
    let said = (lines.split_inclusive('\n')).filter(|l| !l.starts_with("--@ seal "));
    let seal = format!("--@ seal {}\n", hash.finish().to_hex());
    let second = line_end(bytes, 0);
    let stated = (line.strip_prefix(b"--@ antt-checked ")).or_else(|| {
    let without = (bytes[pos..].as_chunks::<64>().0.iter())
    line.strip_prefix(&HEAD_KEY[1..]) == Some(head_digest_of(&head[..before]).as_bytes())
    loop {
    newline.map_or(bytes.len(), |at| from + at + 1)
    None
    out += &body_line;
    out += &format!("--@ digest {}\n", written(h));
    out += &format!("--@ head {}\n", head_digest_of(out.as_bytes()));
    out += &interface.concat();
    pub fn around_what_is_shown(self, body: &[u8]) -> [&[u8]; 2] {
    pub fn note(&mut self, line: &[u8]) {
    pub reads: usize,
    pub shows: usize,
    std::str::from_utf8(stated).ok()?.trim().parse().ok()
    use std::io::Read;
    while bytes[pos..].starts_with(b"--@ ") {
    while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
    written(h)
    written(h)
    }
    }
    }
    }
    }
    }
    }
    })?;
#[derive(Clone, Copy, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A checked file from outside: lines that begin `--@ `, a body, and the sums that seal them.
/// (37 named two layouts, one after the other. So did 41, within one afternoon. 42: a row of the interface says whether it is an axiom, `"axiom"`. 43: a note of the notes line has its kind. 44: the `--@ warnings` line. 45: the directory behind the items, and its `--@ directory` line. 47: an item of the `--@ warnings` line may have two more entries. 52: the `--@ rests-on` line and the reads that hold it. 53: a module that was not admitted whole has a file, with rows that stand for nothing in the kernel and the `--@ skipped` and `--@ refused` lines. 56: compiled functions are the new compiler of matches'. 62: a word of the `--@ imports-written` line may be a path and a module. 63: a definition's type is written ahead of its body, and the directory says what a definition needs by its statement. 64: the directory lists other modules' types too. 65: a part states what each item rests on, and may leave a body out. 68: a row says whether it is marked `pattern`. 69: so does what a table says of a name. 72: a word of the `--@ imports-written` line may be a path and what it meant among mounts. 73: a derived entry lists `Below.0`. 74: a word of the `--@ imports-written` line may be a child and the library mounted there. 76: or a module that could not be had. 78: a name has `◌` for a hole and no marks of an escape. 80: a `passes` line says whether its row denotes an item or a module. 81: a node's record may be marked as its item's own, and records stand in the order of a walk. 82: a sort's derived entry names `set_by_fields`, `"isSet"`. 83: the interface has no `members`. 84: a derived entry names `discrete_by_fields`, `"discrete"`. 85: a position of a `telescope` may be an instance's, and a row says whether it is marked `instance`. 86: a segment of a name that antt made begins with `@`, and the key `Below.0` is `belows`. 87: the `asked`, `not-had`, `applies` and `covers` lines, and the paths behind a `written` line's `-`. 88: the `tactics` line. 90: `..` under `at` and `taken-at`. 91: `"args:N"` in `determined` is a set of later positions, a bit for each, and a constructor's row has it too. 95: `blocks`, the named blocks of a module. The numbers are given out once each, and a landing never leaves the number at or below what it was.)
/// [`crate::head::Stated::content`] without a part's seal.
/// `--@ saw` lines recorded it.) It does not move when the file is written again with
/// `crates/antt/tests/cli_print_json.rs` holds the files that antt writes, the table and the page to one another.
/// `digest` line ([`digest_of`]) and the `body` line.
/// `Header::parse` reads is here, so a reader who holds two objects to one another misses no line. `docs/tooling.md` has the table, and
/// A checksum as a `head` or `digest` line carries it.
/// A module's CONTENT hash: of all that a reader of the module can see of it, and of nothing else. That is what it
/// admits only one; the header ends at the `--@ body` line), and, since format 26, without the list of what the module
/// and source lines as in an artifact.
/// artifact could be written for it at this source hash): `--@ antt-source-only <FORMAT>`, then the kernel
/// body is `body`: the `seal` line ([`seal_of`]) is made anew; the interface line is put after the others, behind the `head` line that seals them; then the
/// can write the cache directory can make them. For tests that forge a file. `None`: it has no `body` line.
/// changes. Part of the `kernel` line. (Not for a new key in the reports of the holes line, a new word of an `asked` line, or the word `alone` in a limits line: antt alone reads those, and
/// file, and tells a run whether a module shows what it showed before. (Until format 35 its readers' `--@ import` and
/// hashed whatever bytes it holds. One function of the file's bytes.
/// header but the interface line. `head` is those lines' bytes.
/// header line left out (the `--@ digest …` line among the leading `--@ ` lines — `Header::parse`
/// How many bytes at the end of a file's body region its two lists take, read off its header lines one at a time: what
/// Its order is the order of the lines in a file ([`crate::head::Stated::lines`]).
/// neither, or states no such number. For whoever is refused a file (`Header::parse`) and wants to tell a file of another format from a damaged one without reading the refusal's words.
/// number, changes nothing.
/// other lines about other modules or other limits, nor for a comment or a position.
/// read ([`crate::head::Stated::parsed_shows`]): a load does not read it, and so does not pay for it. The rest of the body is
/// sha256 of some bytes, as `sha256:<hex>`.
/// shows of its rows and items (`shows`: the list of `shows` as the file holds it, `encode_reads`) and its whole
/// shows. That list is under the content hash ([`content_hash`]), which stands in the head, and is held to it when it is
/// table's hash (`whole_table`: `shallow_exports_hash`), which settles the `pub` view's too. It seals the list in the
/// texts whose files have one checksum, and can have a file hold another's lines further down. Nothing of theirs stands before this line.)
/// The `head` line of a checked file, or of its head alone: the checksum of all that stands before it.
/// the `kernel` line holds the build too, so no build reads another's.)
/// The digest an artifact's `--@ digest` line carries: the checksum (`crate::checksum`) of the file with that one
/// The digest an artifact's `--@ head` line carries (format 25): the checksum of the lines before it, which are all of the
/// The file `bytes` with its `seal`, `head` and `digest` lines made again for the lines and the body that it now has, as whoever
/// The file whose header lines are `lines` (all but the `head`, `digest` and `body` lines, the format's first) and whose
/// The first line of a cache entry that says "this module is elaborated from source" (no
/// The first two lines of a checked file, by which it is told from any other: the second, `seal`, has the SHA-256 of all that the file says. The writer alone makes it. (An author can write two
/// The format's number that a cached file states on its first line, a checked file's or a source-only mark's, whichever build and format wrote it. `None`: it is
/// The format's version: bumped whenever the layout or the meaning of a loaded item
/// The head of a file: its bytes up to the end of its `head` line. No more is read than the blocks that hold them. A file with no such line is given whole.
/// the module shows (`--@ shows`), then its reads (`--@ reads complete`). A line of another kind, or one that states no
/// Where the line of `bytes` that begins at `pos` ends: behind its newline, or where `bytes` ends if it has none.
/// Whether `head` ([`head_of`]) has the checksum that its last line states.
/// Which key of `Header::json`'s object gives what each kind of header line states: the line's word behind `--@ `, and the key. Every kind of line that
];
const HEAD_KEY: &[u8] = b"\n--@ head ";
impl Lists {
pub const FORMAT: u32 = 98;
pub const LINE_KEYS: [(&str, &str); 47] = [
pub const SOURCE_ONLY_MARK: &str = "--@ antt-source-only";
pub fn as_the_file_states(content: &str) -> &str {
pub fn content_hash(whole_table: &str, shows: &[u8]) -> String {
pub fn digest_of(bytes: &[u8]) -> String {
pub fn has_its_sum(head: &[u8]) -> bool {
pub fn head_digest_of(head: &[u8]) -> String {
pub fn head_line(bytes: &[u8]) -> Option<&[u8]> {
pub fn head_of(mut file: impl std::io::Read) -> std::io::Result<Vec<u8>> {
pub fn line_end(bytes: &[u8], pos: usize) -> usize {
pub fn resealed(bytes: &[u8]) -> Option<Vec<u8>> {
pub fn seal_of(bytes: &[u8]) -> Option<&[u8]> {
pub fn sealed(lines: &str, body: &[u8]) -> Vec<u8> {
pub fn sha256(bytes: &[u8]) -> String {
pub fn stated_format(bytes: &[u8]) -> Option<u32> {
pub fn written(h: Xxh64) -> String {
pub struct Lists {
use crate::checksum::Xxh64;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
