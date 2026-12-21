// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! THE RECORD OF WHAT WAS JUDGED: by it a check that is asked for many roots visits only those that an edit can have moved.
//!
//! A module's check is a function of its text, of what it reaches, of the `mod` lines and given children on the way to that, of the project file, the options and
//! the build (docs/packaging.md §4.3a, "What stands above a change"). So a root that was judged once, and of which none of these is other than its judge saw it,
//! STANDS AS JUDGED: it need not be visited.
//!
//! The record is one file of the cache directory ([`FILE`]); the runs under `--allow-holes` have one of their own beside it ([`Of`]). It has a LINE for each module that some run took from a valid checked file, or made from source and wrote a file for, and for each root that was stopped before its first declaration. (One more line is no module's: `HELD_TOGETHER` in `session/standing.rs`.) EACH LINE STANDS BY ITSELF, under its
//! DEEP MARK ([`deep`]): a hash of the run's key, of the module's own mark and its file's content, of its ancestors' shapes, and of the deep marks of the modules that it imports, as the run that judged it
//! held them. A later run asks every mark anew, works the deep marks out from the bottom up over the lines' own edges, and lets a root stand only if its deep mark
//! comes out as its line has it (and neither [`Line::visited`] nor [`Line::under`] stands against it). So a line that is stale, lost, or written by a run over other roots costs a visit, and never a yes.
//! A text that is checked again may come out otherwise all the same, by a fault. So once a run believes a line, each module beneath it must come out with the content that its own line states, or the run starts over ([`Ids`]).
//! A root whose deep mark fails may still hold by its NEAR MARK ([`near`]; `session/standing/above.rs`).
//!
//! TRUST: the record is believed as a checked file is, a file that antt wrote into the cache directory.

use crate::records::{Reader, put_str, put_uint};
use crate::scope::Led;
use crate::span::Span;
use antt_text::hash::{Digest, Sha256};

/// The record's name in the cache directory. No module's file has it: those all end in `.oantt`.
pub(crate) const FILE: &str = "judged";

const MAGIC: &[u8] = b"antt-judged-41\n";

/// Which of a cache directory's two records. A run under `--allow-holes` says more of a module than a run without the flag, and its key is another. So it keeps
/// lines of its own, in a file of its own, and two runs over one directory, one with the flag and one without, do not write over one another's lines. Each file begins with words of its
/// own, so that a copy of the one is not read as the other.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Of {
    /// [`FILE`]
    #[default]
    Plain,
    WithHoles,
}

impl Of {
    pub(crate) fn file(self) -> &'static str {
        match self {
            Of::Plain => FILE,
            Of::WithHoles => "judged-with-holes",
        }
    }

    fn magic(self) -> &'static [u8] {
        match self {
            Of::Plain => MAGIC,
            Of::WithHoles => b"antt-judged-with-holes-42\n",
        }
    }
}

/// The flags of a line that has [`Line::below`], [`Line::unread`], [`Line::by_its_head`], [`Line::sum`], [`Line::writes_names`] and [`Line::under`].
const BELOW: u64 = 16;
const UNREAD: u64 = 32;
const BY_ITS_HEAD: u64 = 64;
const SUM: u64 = 128;
const WRITES_NAMES: u64 = 256;
const UNDER: u64 = 512;

/// How many bytes a line's hashes take.
const HASHES: usize = 224;

/// No line.
const NONE: u32 = u32::MAX;

/// The names that a run's new lines name, each kept once. A line has some 36 edges, so the lines name their modules by these numbers, and what a name's number
/// in the file will be is worked out once a name, not once an edge ([`Record::write`]).
#[derive(Default)]
pub(crate) struct Named {
    names: Vec<String>,
    index: crate::hash::TextMap<String, u32>,
}

impl Named {
    /// The number of `name` here.
    pub(crate) fn number(&mut self, name: &str) -> u32 {
        if let Some(&known) = self.index.get(name) {
            return known;
        }
        let new = self.names.len() as u32;
        self.names.push(name.to_string());
        self.index.insert(name.to_string(), new);
        new
    }
}

/// A line, as a run makes it. Modules are named by their numbers in the [`Named`] that goes with the lines.
#[derive(Clone, Debug)]
pub(crate) struct Line {
    pub name: u32,
    /// what says that the module is what it was: a hash of its [`crate::session::Modules::mark`], or of the hash that stands for its source
    pub mark: Digest,
    /// [`shape`]
    pub shape: Digest,
    /// whether that is of children that were given for the module: then it does not stand under the module's mark, as a text's `mod` lines do
    pub given: bool,
    /// [`deep`]
    pub deep: Digest,
    /// [`near`]
    pub near: Digest,
    pub face: Face<Fixed>,
    /// its file states how names are written, which goes by all that the module reaches ([`crate::artifact::Header::written`])
    pub writes_names: bool,
    /// If what is said of it may go by the tables of what libraries pass on: a hash of the run's key and of those. It stands only under the same, though what imports it may.
    pub under: Option<Digest>,
    /// the modules that it imports or names by a path, in the order of its edges; then what else its check looked at; then the children that its `mod` lines declare, unless it was stopped
    pub edges: Vec<(u32, Edge)>,
    /// [`crate::session::ModuleReport::walked`], if the module has a text and was not stopped
    pub walked: Vec<(u32, Span, Led)>,
    pub library: Option<String>,
    pub declarations: usize,
    pub items: usize,
    /// how long its checked file is, in bytes, as it lay at the module's place in the cache's own directory when the line was made; 0: none lay there
    pub bytes: u64,
    /// What tells that file from any other (`session::below::mark_of`), if the run judged or wrote it there. A file that another run has put there can have the same length.
    pub sum: Option<String>,
    /// whether its file names a native extension: a run lists such modules ([`crate::session::LibraryChecked::cached_with_natives`])
    pub natives: bool,
    /// It does not stand itself, though what imports it may: its checked file states a declaration that was refused, and serves the module's readers alone
    /// ([`crate::artifact::Stated::refused`]), and the line does not say the refusals. Every run checks such a module anew. Or it only waits, over a refusal at the step limit, and every run visits it.
    /// Or its words may rest on files that it does not reach.
    pub visited: bool,
    /// [`crate::session::ModuleReport::over_a_file_in_part`]
    pub over_in_part: bool,
    /// Its checked file lay in a directory below the cache's own, and not in that one. The length is asked on the same side again: a file of another text can have
    /// the very length, and one may lie below where the module's own is gone. The string tells that file from any other (`session::below::mark_of`).
    pub below: Option<String>,
    /// That string is under its deep mark ([`with_its_file`]): the file is a lower step's, and no stated hash holds it. Such a file is forgiven some of what it read (`crate::carried`), so two
    /// files of one text can both be taken, with other items.
    pub by_its_head: bool,
    /// what a run says of the module while it leaves it unopened, or what stopped it
    pub says: Option<crate::artifact::Says>,
    /// what the graph needs of the module where it is not read, if it need not be (`session::standing::Unread`); of the line `HELD_TOGETHER`, its ids
    pub unread: Option<String>,
}

impl Line {
    /// A line that speaks of no checked file, with nothing but its name and its three hashes.
    pub(crate) fn of_no_file(name: u32, [mark, shape, deep]: [Digest; 3]) -> Line {
        Line {
            name,
            mark,
            shape,
            given: false,
            deep,
            near: NO_MARK,
            face: Face {
                content: Fixed(NO_MARK),
                graph: NO_MARK,
                holes: 0,
                stands: 0,
                shown: NO_MARK,
            },
            writes_names: false,
            under: None,
            edges: Vec::new(),
            walked: Vec::new(),
            library: None,
            declarations: 0,
            items: 0,
            bytes: 0,
            sum: None,
            natives: false,
            visited: false,
            over_in_part: false,
            below: None,
            by_its_head: false,
            says: None,
            unread: None,
        }
    }
}

/// A mark that never comes out. As a content hash: no file.
pub(crate) const NO_MARK: Digest = Digest([0; 32]);

/// A module's FACE: what the check of a module that imports it or looks at it can see of it, but for its place in the tree of modules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Face<Id = Digest> {
    /// of its checked file ([`crate::artifact::content_hash`]): as a line states it, or [`Fixed`]
    pub content: Id,
    /// [`graph_mark`]
    pub graph: Digest,
    /// under `--allow-holes`: a sum of the holes under each of its items
    pub holes: u128,
    /// its layer and height in the unfolding order, which follow from `graph`
    pub stands: u64,
    /// its own share of `graph`: what the display may ask of it ([`crate::elab::around::Node::hash`])
    pub shown: Digest,
}

impl<Id> Face<Id> {
    pub(crate) fn with<Other>(self, content: Other) -> Face<Other> {
        let Face {
            graph,
            holes,
            stands,
            shown,
            ..
        } = self;
        Face {
            content,
            graph,
            holes,
            stands,
            shown,
        }
    }
}

/// WHAT EACH MODULE IS IN ONE ATTEMPT OF A CHECK: the content hash of its checked file, or [`NO_MARK`] if it has none. A name gets its id once: from a line that the run believes
/// (`session/standing`), when it holds above an edit, or at the end of its turn. The table goes by a hash of the name.
pub(crate) struct Ids(crate::hash::Map<u128, Digest>);

/// An id that [`Ids`] holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Fixed(Digest);

impl Fixed {
    pub(crate) fn id(self) -> Digest {
        self.0
    }
}

impl Ids {
    pub(crate) fn with_room_for(names: usize) -> Ids {
        Ids(crate::hash::Map::with_capacity(names))
    }

    /// Gives `name` the id `id`. `None`: it has another.
    pub(crate) fn fix(&mut self, name: &str, id: Digest) -> Option<Fixed> {
        let is = *self.0.entry(half(name.as_bytes())).or_insert(id);
        (is == id).then_some(Fixed(id))
    }

    pub(crate) fn of(&self, name: &str) -> Option<Fixed> {
        self.0.get(&half(name.as_bytes())).copied().map(Fixed)
    }

    /// The face that a line states of `name`, if the module has the id that the line states.
    pub(crate) fn as_stated(&self, name: &str, face: Face) -> Option<Face<Fixed>> {
        Some(face.with(self.of(name).filter(|it| it.0 == face.content)?))
    }
}

/// A hash of the import graph from a module down: the names, which modules have kernel items, [`Face::shown`], and which imports count for the unfolding order (`imports`: each one's own mark,
/// and that).
pub(crate) fn graph_mark(
    (name, has_items, shown): (&str, bool, Digest),
    mut imports: Vec<(Digest, bool)>,
) -> Digest {
    imports.sort_unstable_by_key(|(mark, counts)| (mark.0, !counts));
    imports.dedup_by_key(|(mark, _)| *mark);
    let mut h = Sha256::new();
    h.bytes(b"antt-graph-1");
    h.bytes(name.as_bytes());
    h.u64(u64::from(has_items));
    h.bytes(&shown.0);
    for (mark, counts) in imports {
        h.bytes(&mark.0);
        h.u64(u64::from(counts));
    }
    h.finish()
}

/// A module's name and face, with its own shape and its ancestors' (`shapes`), in one hash.
pub(crate) fn seen(name: &str, shapes: &[Digest], face: &Face) -> Digest {
    let mut h = Sha256::new();
    h.bytes(name.as_bytes());
    h.bytes(&face.holes.to_le_bytes());
    for it in [&face.content, &face.graph].into_iter().chain(shapes) {
        h.bytes(&it.0);
    }
    h.finish()
}

/// A module's NEAR MARK: as [`deep`], but that `edges` has [`seen`] of each module, and not its deep mark. It moves only with what the module's check could see.
pub(crate) fn near<'a>(
    (key, name, mark): (&Digest, &str, &Digest),
    shapes: &[Digest],
    edges: impl Iterator<Item = Result<Digest, &'a str>>,
) -> Digest {
    deep(key, name, mark, &NO_MARK, shapes.iter().copied(), edges)
}

/// What a line's edge leads to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Edge {
    /// a module that the line's module imports or names by a path: all that it is bears on the check
    Import = 0,
    /// a module that a lower step's file brings into the graph, since its check looked at it: as an import, but that the module's table does not reach it
    Brought = 1,
    /// a child that a `mod` line of the module declares: only that it can be had bears on the check
    Child = 2,
    /// a module that its check looked at and that is on none of its edges (a `saw` line of its file): as an import, but that no answer lists it as one
    Saw = 3,
    /// an import by a `use` line that nothing uses: it counts for nothing in the unfolding order
    Idle = 4,
}

impl Edge {
    /// Whether the module at its end is in the graph for this module's sake.
    pub(crate) fn fetches(self) -> bool {
        matches!(self, Edge::Import | Edge::Idle | Edge::Brought)
    }
}

/// A module's SHAPE: the children that its `mod` lines declare or that are given for it, each with whether it is `pub`; and which of the two it is (`given`).
pub(crate) fn shape<'a>(given: bool, children: impl Iterator<Item = (&'a str, bool)>) -> Digest {
    let mut h = Sha256::new();
    h.bytes(b"antt-shape-1");
    h.u64(u64::from(given));
    for (name, public) in children {
        h.bytes(name.as_bytes());
        h.u64(u64::from(public));
    }
    h.finish()
}

/// The mark that goes into the deep mark: the module's own, with the content of its file ([`Face::content`]), and with `head`, the head of that file, if the line goes by it ([`Line::by_its_head`]).
pub(crate) fn with_its_file(mark: Digest, content: Digest, head: Option<&str>) -> Digest {
    let mut h = Sha256::new();
    h.bytes(&mark.0);
    h.bytes(&content.0);
    h.bytes(head.unwrap_or_default().as_bytes());
    h.finish()
}

/// A module's DEEP MARK. `shape`: its own. `ancestors`: theirs. `edges`: for each module that it imports the deep mark of that; or the name of a child that its `mod` lines declare, which
/// can be had.
pub(crate) fn deep<'a>(
    key: &Digest,
    name: &str,
    mark: &Digest,
    shape: &Digest,
    ancestors: impl Iterator<Item = Digest>,
    edges: impl Iterator<Item = Result<Digest, &'a str>>,
) -> Digest {
    let mut h = Sha256::new();
    h.bytes(b"antt-deep-1");
    h.bytes(&key.0);
    h.bytes(name.as_bytes());
    h.bytes(&mark.0);
    h.bytes(&shape.0);
    for shape in ancestors {
        h.bytes(&shape.0);
    }
    h.bytes(b"edges");
    for edge in edges {
        match edge {
            Ok(deep) => h.bytes(&deep.0),
            Err(child) => {
                h.bytes(b"child");
                h.bytes(child.as_bytes());
            }
        }
    }
    h.finish()
}

/// What a line holds beside its hashes and its edges, as it is read: the fields of those names of [`Line`].
#[derive(Debug)]
pub(crate) struct Rest<'r> {
    pub library: Option<&'r str>,
    pub declarations: usize,
    pub items: usize,
    pub bytes: u64,
    pub natives: bool,
    pub given: bool,
    pub visited: bool,
    pub over_in_part: bool,
    pub below: Option<&'r str>,
    pub by_its_head: bool,
    /// [`crate::artifact::Says`]
    pub says: Option<[&'r str; crate::artifact::SAID]>,
    pub unread: Option<&'r str>,
    pub sum: Option<&'r str>,
    pub face: Face,
    pub writes_names: bool,
    pub under: Option<Digest>,
}

/// Drops the line of the module `name` from the record `of` in the cache directory `dir`. A line that is marked to be visited stays ([`Line::visited`]): every run visits such a module, and
/// without the line nothing above it could stand.
pub(crate) fn forget(dir: &std::path::Path, of: Of, name: &str) {
    let record = Record::read_of(dir, of);
    let dropped = (record.number(name).filter(|&k| record.has_a_line(k)))
        .filter(|&k| !(record.rest(k)).is_some_and(|line| line.visited || line.keeps_refusals()));
    if let Some(dropped) = dropped {
        record.write(dir, &Named::default(), Vec::new(), &[dropped]);
    }
}

impl Rest<'_> {
    /// Whether it says the refusals of its module. Such a line stays too: they hold under its deep mark, whatever lies at the file's place.
    pub(crate) fn keeps_refusals(&self) -> bool {
        (self.says).is_some_and(|says| crate::session::KeptRefusals::is_said_by(says[6]))
    }
}

fn put_walked(
    out: &mut Vec<u8>,
    rows: impl ExactSizeIterator<Item = (u32, Span, Led)>,
    number: &[u32],
) {
    put_uint(out, rows.len() as u64);
    for (to, at, by) in rows {
        let by_name = u64::from(by == Led::ByName);
        put_uint(out, u64::from(number[to as usize]) * 2 + by_name);
        put_uint(out, u64::from(at.start));
        put_uint(out, u64::from(at.end.wrapping_sub(at.start)));
    }
}

fn walked_from(r: &mut Reader<'_>) -> Option<(u32, Span, Led)> {
    let mut number = || u32::try_from(r.uint().ok()?).ok();
    let (to, start, length) = (number()?, number()?, number()?);
    let end = start.wrapping_add(length);
    let by = [Led::ByAnItem, Led::ByName][to as usize % 2];
    Some((to / 2, Span { start, end }, by))
}

/// Where a line's parts lie in the record's bytes.
#[derive(Clone, Copy, Debug)]
struct At {
    name: u32,
    /// the mark, and behind it the shape, the deep mark, the near mark and the three hashes of the face
    hashes: u32,
    /// in [`Record::edges`]
    edges: (u32, u32),
    /// [`Line::walked`]
    walked: u32,
    /// the library, the counts, the flags, what it says
    rest: u32,
    end: u32,
}

/// The record as a run reads it. Nothing of a line is copied out until it is asked for.
#[derive(Default)]
pub(crate) struct Record {
    /// which of the directory's two it is, and so where [`Record::write`] puts it
    of: Of,
    bytes: Vec<u8>,
    /// every name that the record knows, a line's or an edge's, sorted
    names: Vec<(u32, u32)>,
    /// by name: its line
    line_of: Vec<u32>,
    lines: Vec<At>,
    /// eight times the number of the name, and the [`Edge`]
    edges: Vec<u32>,
    /// by a sum of the name: its number
    index: crate::hash::Map<u64, u32>,
}

/// Half of the SHA-256 of `bytes`, where a checksum would not do: an author can make two names or lists that have one checksum.
pub(crate) fn half(bytes: &[u8]) -> u128 {
    u128::from_le_bytes(*Sha256::digest(bytes).0.first_chunk().expect("it has 32"))
}

/// A checksum: against damage, and for an index whose hits are confirmed.
pub(crate) fn sum(bytes: &[u8]) -> u64 {
    let mut h = crate::checksum::Xxh64::new();
    h.update(bytes);
    h.finish()
}

impl Record {
    /// The plain record in the cache directory `dir` ([`Record::read_of`]).
    #[cfg(test)]
    pub(crate) fn read(dir: &std::path::Path) -> Record {
        Self::read_of(dir, Of::Plain)
    }

    /// The record `of` in the cache directory `dir`. Empty if there is none, if it is another build's, or if it is not whole.
    pub(crate) fn read_of(dir: &std::path::Path, of: Of) -> Record {
        let bytes = std::fs::read(dir.join(of.file())).unwrap_or_default();
        Self::parse(bytes, of).unwrap_or_else(|| Record::empty(of))
    }

    pub(crate) fn empty(of: Of) -> Record {
        Record {
            of,
            ..Record::default()
        }
    }

    fn parse(bytes: Vec<u8>, of: Of) -> Option<Record> {
        // (places in the file are kept in 32 bits)
        let body = (bytes.len().checked_sub(8)).filter(|_| u32::try_from(bytes.len()).is_ok())?;
        if sum(&bytes[..body]).to_le_bytes() != bytes[body..] || !bytes.starts_with(of.magic()) {
            return None;
        }
        let mut r = Reader {
            bytes: &bytes[..body],
            pos: of.magic().len(),
        };
        if r.str().ok()? != crate::artifact::kernel_id() {
            return None;
        }
        // (each name and each line takes a byte at the least: so a forged count asks for no more room than a small multiple of the file's length)
        let n = Some(r.uint().ok()? as usize).filter(|&n| n <= body)?;
        let (mut names, mut index) = (Vec::with_capacity(n), crate::hash::Map::default());
        let mut last: Option<&str> = None;
        for k in 0..n {
            let name = r.str().ok()?;
            // (in order, each once: [`Record::write`] goes by that)
            if last.replace(name).is_some_and(|last| last >= name) {
                return None;
            }
            names.push(((r.pos - name.len()) as u32, name.len() as u32));
            index.insert(sum(name.as_bytes()), k as u32);
        }
        let m = Some(r.uint().ok()? as usize).filter(|&m| m <= n)?;
        let (mut lines, mut edges) = (Vec::with_capacity(m), Vec::new());
        let mut line_of = vec![NONE; n];
        for k in 0..m {
            let name = r.uint().ok()? as u32;
            // (at most one line for a name: a second makes the record unreadable)
            if std::mem::replace(line_of.get_mut(name as usize)?, k as u32) != NONE {
                return None;
            }
            let hashes = r.pos as u32;
            r.take(HASHES).ok()?;
            let from = edges.len() as u32;
            for _ in 0..r.uint().ok()? {
                let edge = r.uint().ok()? as u32;
                if (edge / 8) as usize >= n {
                    return None;
                }
                edges.push(edge);
            }
            let walked = r.pos as u32;
            for _ in 0..r.uint().ok()? {
                walked_from(&mut r).filter(|it| (it.0 as usize) < n)?;
            }
            let rest = r.pos as u32;
            r.str().ok()?;
            for _ in 0..6 {
                r.uint().ok()?;
            }
            let flags = r.uint().ok()?;
            r.take(if flags & UNDER == 0 { 0 } else { 32 }).ok()?;
            let texts = u64::from((flags & (BELOW | UNREAD | SUM)).count_ones());
            for _ in 0..r.uint().ok()? + texts {
                r.str().ok()?;
            }
            lines.push(At {
                name,
                hashes,
                edges: (from, edges.len() as u32),
                walked,
                rest,
                end: r.pos as u32,
            });
        }
        (r.pos == body).then_some(())?;
        Some(Record {
            of,
            bytes,
            names,
            line_of,
            lines,
            edges,
            index,
        })
    }

    pub(crate) fn names(&self) -> usize {
        self.names.len()
    }

    fn text(&self, (at, len): (u32, u32)) -> &str {
        // (held to be UTF-8 when the record was parsed)
        std::str::from_utf8(&self.bytes[at as usize..(at + len) as usize]).unwrap_or_default()
    }

    pub(crate) fn name(&self, k: u32) -> &str {
        self.text(self.names[k as usize])
    }

    /// The number of the name `name`, if the record knows it.
    pub(crate) fn number(&self, name: &str) -> Option<u32> {
        let k = *self.index.get(&sum(name.as_bytes()))?;
        (self.name(k) == name).then_some(k)
    }

    fn at(&self, k: u32) -> Option<&At> {
        self.lines.get(self.line_of[k as usize] as usize)
    }

    pub(crate) fn has_a_line(&self, k: u32) -> bool {
        self.line_of[k as usize] != NONE
    }

    pub(crate) fn mark(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes))
    }

    fn hash_at(&self, at: u32) -> Digest {
        let mut h = [0u8; 32];
        h.copy_from_slice(&self.bytes[at as usize..at as usize + 32]);
        Digest(h)
    }

    pub(crate) fn shape(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes + 32))
    }

    pub(crate) fn deep(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes + 64))
    }

    pub(crate) fn near(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes + 96))
    }

    /// [`Face::content`], with nothing else read.
    pub(crate) fn content(&self, k: u32) -> Option<Digest> {
        Some(self.hash_at(self.at(k)?.hashes + 128))
    }

    /// [`Rest::face`], with less read.
    pub(crate) fn face(&self, k: u32) -> Option<Face> {
        self.face_and_rest(k).map(|it| it.1)
    }

    fn unpacked(e: u32) -> (u32, Edge) {
        let kind = match e % 8 {
