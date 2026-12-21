// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which roots of a check STAND AS JUDGED, and what is said of them (`crate::judged` has the record and the rule).
//!
//! This stands in front of the checking loop and behind it. In front: the roots that stand, or wait ([`above`]), are taken out of what the loop is asked for, and where it comes to one all the same it may have it from its line ([`Unread`]). Behind: a
//! report is made for each of the others from its line, the reports are put in the order that a run over all roots gives, and a line is made for each module that the loop took from a valid file, or
//! made from source and wrote a file for.
//!
//! A run goes by several records: its own, and those of the other kind of run, with `--allow-holes` or without, that it can read ([`Front::sources`]).

pub(crate) use kept::KeptRefusals;
use kept::KeptStop;
#[cfg(test)]
pub(crate) use kept::MET_EARLIER;
pub(crate) use kept::room as room_for_terms;

mod kept;

use super::*;
use crate::elab::around::{Denotes, Row};
use crate::judged::{Edge, Face, Fixed, Ids, Line, NO_MARK, Of, Record, with_its_file};
use antt_text::hash::Digest;
use source::Source;

mod above;
mod source;

pub(super) use above::AtTheEnd;

/// The name of a line that is of no module. Under the run's key, its edges are the parts and the lower steps' modules that one run took with all of them in its graph; its `unread` lists [`short`] of each one's id, in the order of the edges.
const HELD_TOGETHER: &str = " held together";

/// Another. Under the run's key, its edges are [`tree::LinesByParts`]: those of the kind `Child` are the children that are not `pub`.
const LINES_BY_PARTS: &str = " lines by parts";

/// Another. It says that no check has written the record. A run that prints writes no other record: its key may be another, and what it prints gets no line.
const PRINTED: &str = " printed";

/// A mark that was stated for a module ([`Modules::mark`]), or (`summed`) the hash that stands for its source, as a line keeps it.
fn kept_as(summed: bool, mark: &str) -> Digest {
    let mut h = antt_text::hash::Sha256::new();
    h.u64(u64::from(summed));
    h.bytes(mark.as_bytes());
    h.finish()
}

/// A content hash as a line keeps it.
pub(super) fn content_as_kept(content: &str) -> Digest {
    kept_as(true, content)
}

/// Half of an id.
fn short(content: Fixed) -> u128 {
    u128::from_le_bytes(*content.id().0.first_chunk().expect("it has 32"))
}

/// Whether `name` can come as a part alone. The sums of the parts are in the key, so it has one mark; and one shape, unless its plug-in gives it children.
fn is_absent(name: &str, resolve: &mut Resolve<'_>) -> bool {
    resolve.plugins().lack(name) && resolve.no_module(name).is_some()
}

/// For the key: the libraries that are not at hand, and the sums of what the directories below carry. `None`: a sum is missing, and the check goes by no record.
pub(super) fn carried_below(opts: &CheckOptions, resolve: &Resolve<'_>) -> Option<Vec<Vec<u8>>> {
    let steps = opts.cache_below.iter().filter(|b| b.is_a_steps());
    carried_with(|| below::sums_of(steps), resolve)
}

fn carried_with(
    sums: impl FnOnce() -> Option<Vec<Vec<u8>>>,
    resolve: &Resolve<'_>,
) -> Option<Vec<Vec<u8>>> {
    let plugins = resolve.plugins();
    let mut all = Vec::from_iter(plugins.absent().iter().map(|it| it.as_bytes().to_vec()));
    if !all.is_empty() {
        all.extend(sums()?);
        // (so that no such list begins another)
        all.insert(0, all.len().to_string().into());
    }
    Some(all)
}

/// The mark of the module `name` as it is now; and the module, if it had to be handed over and hashed for that. `None`: the module cannot be had.
fn mark_now(name: &str, resolve: &mut Resolve<'_>) -> Option<(Digest, Option<ModuleText>)> {
    // (The name is a line's, which nobody wrote in this run: it may be of a library that the project no longer has.)
    resolve
        .named_whole(name)
        .ok()
        .filter(|whole| whole == name)?;
    if is_absent(name, resolve) {
        return Some((kept_as(false, crate::carried::NOTHING), None));
    }
    match resolve.mark(name) {
        // (a plug-in that states a mark vouches that the module can be had; antt does not ask)
        Some(mark) => Some((kept_as(false, &mark), None)),
        // (A module may be refused though its file can be read: a folder on the way to it may be a link.)
        None if resolve.no_module(name).is_some() => None,
        None => {
            let text = resolve.read(name).ok()?;
            Some((kept_as(true, &tree::hash_of(&text, resolve)), Some(text)))
        }
    }
}

/// Those of the modules `names` that have moved since a check under `opts` last judged them: no record that such a check goes by has a line for the module with the mark that it has now.
/// It goes by the module's own text or stated mark, and not by what lies beneath it. It is a hint for a host that plans its runs: no check goes by it.
/// (A check that carries, records info or hands its session back writes no line, so after such checks alone all have moved.)
pub fn have_moved(names: &[String], resolve: &mut Resolve<'_>, opts: &CheckOptions) -> Vec<String> {
    let dirs = (opts.cache.iter().map(|cache| &cache.dir)).chain(
        (opts.cache_below.iter())
            .filter(|below| opts.allow_holes && below.archive.is_none())
            .map(|below| &below.dir),
    );
    let of_the_flag = (opts.cache.iter()).map(|cache| Record::read_of(&cache.dir, Of::WithHoles));
    let records: Vec<Record> = (dirs.map(|dir| Record::read_of(dir, Of::Plain)))
        .chain(of_the_flag)
        .collect();
    let moved = |name: &&String| {
        let was = (records.iter()).filter_map(|record| record.mark(record.number(name)?));
        let was: Vec<Digest> = was.collect();
        was.is_empty() || mark_now(name, resolve).is_none_or(|(now, _)| !was.contains(&now))
    };
    names.iter().filter(moved).cloned().collect()
}

/// The mark of a module that the loop has come to, which went by `text`. `None`: a mark is stated for it that is not the identity under which `text` was handed over, or for a text that
/// its plug-in does not make ([`crate::plugin::Plugin::mark`] says what a mark is to be). Such a module gets no line.
fn mark_of(text: &ModuleText, resolve: &mut Resolve<'_>) -> Option<Digest> {
    if is_absent(&text.name, resolve) {
        return Some(kept_as(false, crate::carried::NOTHING));
    }
    let Some(mark) = resolve.mark(&text.name) else {
        return Some(kept_as(true, &tree::hash_of(text, resolve)));
    };
    let said = text.plugin.as_ref().filter(|said| said.built.is_some())?;
    (mark == format!("{}\0{}", said.by.as_ref()?, said.identity)).then(|| kept_as(false, &mark))
}

/// A module's shape ([`crate::judged::shape`]), of its children in any order. `given`: they are given for it, and not declared by its `mod` lines.
fn shape_of(given: bool, mut children: Vec<Child>) -> Digest {
    // (in the order of the names; of two lines for one name the one written first stands first, as in the tree of modules)
    children.sort_by(|a, b| a.name.cmp(&b.name));
    crate::judged::shape(given, children.iter().map(|c| (c.name.as_str(), c.public)))
}

/// THE KEY: all that bears on every module's check and is no module's, but for the tables by which names are written ([`Line::under`]). What the key of a record pack begins with ([`key_prefix`]: the build, the limits and the arena's room as they were
/// resolved, the native extensions that are enabled or added); the project's libraries by name, each with its dependencies and whether a plug-in serves it, and which of them is the session's own;
/// `carried`, which stands for the parts ([`carried_below`]). Where a library's files lie is not in it: the texts stand under their marks.
///
/// The options are taken apart with every field named and no `..`, as in [`key_prefix`]: whoever adds a field must say here whether it bears on what a check says of a module.
///
/// `allow_holes`: the key is that of a run under these options with `--allow-holes`, or without it. (A run also goes by lines that runs of the other kind have made.)
fn key(
    (opts, carried): (&CheckOptions, &[Vec<u8>]),
    resolve: &Resolve<'_>,
    allow_holes: bool,
) -> Digest {
    let CheckOptions {
        // under [`key_prefix`]
        limits: _,
        natives: _,
        folds: _,
        heads: _,
        parts_of_the_goal: _,
        kernel: _,
        // given apart
        allow_holes: _,
        // it decides which interfaces lie below, and whether any is taken: both are in `carried`
        interfaces: _,
        // with any of these three no check goes by the record ([`check_modules_once`])
        record_info: _,
        carry: _,
        session_wanted: _,
        // it moves no answer
        by_statement: _,
        // they act only on what is shown of the one file that `antt report` or the editor is given, or of a module that is printed
        for_a_report: _,
        implicits_shown: _,
        no_advice: _,
        whole_types: _,
        types_within: _,
        computed_types: _,
        normal_form_of: _,
        // where saved results lie, and which are kept: not what they are (but for `carried`)
        cache: _,
        cache_below: _,
        keeps_records: _,
        keeps_files: _,
        // antt-text's, unless a test puts a wrong one in its place
        item_encoder: _,
        // a line's goals say whether they were only counted ([`Found::said`])
        shows_goals: _,
        // a line says whether it has the list ([`Found::said`])
        lists_tactics: _,
        // under [`Source::with_tables`]
        passes: _,
        // it is told, and gives nothing back
        progress: _,
        places: _,
        // held against each report when the report is made, also one that is made from a line
        axioms: _,
    } = opts;
    let mut h = antt_text::hash::Sha256::new();
    h.bytes(b"antt-judged-key-1");
    h.bytes(&key_prefix_under(opts, allow_holes));
    if let Some((project, root)) = resolve.project() {
        h.u64(root.map_or(u64::MAX, |root| root as u64));
        h.u64(project.libraries.len() as u64);
        // (taken apart without `..`: a new field of `Library` does not compile here until someone has decided whether it belongs in the key)
        for crate::project::Library { name, source, deps } in &project.libraries {
            h.bytes(name.as_bytes());
            let of_files = matches!(source, crate::project::Source::Folder { .. });
            h.u64(u64::from(!of_files));
            h.u64(deps.len() as u64);
            deps.iter().for_each(|&dep| h.u64(dep as u64));
        }
        for mount in &project.mounts {
            h.bytes(format!("{mount:?}").as_bytes());
        }
    }
    carried.iter().for_each(|it| h.bytes(it));
    h.finish()
}

fn lets_stand_below(name: &str, resolve: &Resolve<'_>) -> bool {
    let plugins = resolve.plugins();
    plugins.leave_to_a_file(name) || plugins.of_module(name).is_some_and(|it| it.stands_below())
}

/// The proper beginnings of a module's name that are modules' names, the shortest first.
fn ancestors(name: &str) -> impl Iterator<Item = &str> {
    name.match_indices('.').map(|(at, _)| &name[..at])
}

/// What is now at the paths `lost` ([`KeptStop::lost`]) of the module `from`: all that the resolver says of each beginning of each, read from `from` and as a whole name. It goes under
/// the deep mark of `from`, as a head does.
fn what_is_at(
    (lost, from): (&[String], &str),
    resolve: &mut Resolve<'_>,
    shape: &mut dyn FnMut(&str, &mut Resolve<'_>) -> Option<Digest>,
) -> String {
    let mut all = String::new();
    for at in (lost.iter()).flat_map(|path| ancestors(path).chain([path.as_str()])) {
        let written = resolve.resolve_or_why(Some(from), at);
        for named in [written.map_err(|why| why.words()), resolve.named_whole(at)] {
            let said = named.as_deref().ok().map(|name| {
                let why_not = (resolve.read(name).err(), resolve.no_module(name));
                let mark = mark_now(name, resolve).map(|it| it.0);
                let wants = resolve.wants_its_text(name);
                (why_not, wants, mark, shape(name, resolve))
            });
            all.push_str(&format!("{named:?} {said:?}\n"));
        }
    }
    all
}

/// What has been asked of the project as it is now, by the modules' names. It is the same whichever record's walk asks, and is asked once.
struct Now {
    /// Whether several records are walked. With one, nothing is asked twice, and nothing is kept by name that the walk keeps by number.
    shared: bool,
    /// a module's mark; `None`: the module cannot be had
    marks: crate::hash::Map<String, Option<Digest>>,
    /// What was handed over of a module. It is here if the module's mark had to be summed (with one record: and is its line's), or if what its line says has places, which are
    /// places of the text.
    texts: crate::hash::Map<String, ModuleText>,
    /// a module's shape; `None`: it cannot be told
    shape: crate::hash::Map<String, Option<Digest>>,
    /// of a module that has been asked about: whether its children are given, and they in the order of their names; `None`: it cannot be told
    #[allow(clippy::type_complexity)]
    children: std::cell::RefCell<crate::hash::Map<String, Option<(bool, Vec<Child>)>>>,
    /// where checked files are looked for
    places: (Cache, Lower),
    /// the directories below that are no step's
    plain: Vec<std::path::PathBuf>,
    /// what the cache's own directory held when it was first asked for; `None`: it cannot be listed
    listed: std::cell::OnceCell<Option<below::Listed>>,
    /// whether a file may lie at its module's second place ([`Cache::second_place_of`])
    second_places: bool,
    /// [`CheckOptions::shows_goals`]
    shows_goals: fn(&str, bool) -> bool,
    /// [`CheckOptions::lists_tactics`]
    lists_tactics: fn(&str) -> bool,
    stack: antt_terms::StackBudget,
    ids: Ids,
}

impl Now {
    /// [`below::met_first`]. Most lower modules have no file in the cache's own directory, so that is listed once and not asked for each. A file that comes there later
    /// is not seen, as one that comes after a look is not: the module then goes by the file below, which was judged.
    fn met_first(&self, name: &str, also_below: bool) -> Option<(ReadFrom, u64)> {
        let (cache, below) = &self.places;
        let below = Some(below).filter(|below| also_below && !below.is_empty());
        let listed = || {
            self.listed
                .get_or_init(|| below::Listed::of(cache))
                .as_ref()
        };
        let lacks = below.is_some() && listed().is_some_and(|it| it.lacks(name));
        below::met_first((!lacks).then_some(cache), below, name)
    }

    /// For each module above `name` in the tree of modules, the [`crate::judged::shape`] that it would have with no child but the one on the way down to `name`.
    fn way_down_to(&self, name: &str, resolve: &mut Resolve<'_>) -> Option<Vec<Digest>> {
        let mut known = self.children.borrow_mut();
        let line = |above: &str| {
            if !known.contains_key(above) {
                let mut its = match resolve.children_given(above) {
                    Some(given) => Some((true, given)),
                    None if is_absent(above, resolve) => Some((false, Vec::new())),
                    None => declared_by(above, self.stack, resolve).map(|mods| (false, mods)),
                };
                (its.iter_mut()).for_each(|(_, all)| all.sort_by(|a, b| a.name.cmp(&b.name)));
                known.insert(above.to_string(), its);
            }
            let (given, all) = known[above].as_ref()?;
            let child = antt_text::show::first_name(&name[above.len() + 1..]);
            let at = all.partition_point(|it| *it.name < *child);
            let line = all.get(at).filter(|it| it.name == child);
            let line = line.map(|it| (child, it.public));
            Some(crate::judged::shape(*given, line.into_iter()))
        };
        ancestors(name).map(line).collect()
    }
}

/// The children that the `mod` lines of the module `name` declare. `None`: it cannot be had, or its header cannot be read.
fn declared_by(
    name: &str,
    stack: antt_terms::StackBudget,
    resolve: &mut Resolve<'_>,
) -> Option<Vec<Child>> {
    (resolve.named_whole(name).is_ok_and(|whole| whole == name)
        && resolve.no_module(name).is_none())
    .then(|| resolve.read(name).ok())
    .flatten()
    .and_then(|text| tree::Header::scanned(&text.src, stack).ok())
    .map(|header| header.mods)
}

/// What the walk over a record has found, by the record's numbers of the names.
struct Found {
    /// 0: not met; 1: in hand; 2: done
    met: Vec<u8>,
    /// whether the module's mark is its line's, once asked
    holds: Vec<Option<bool>>,
    /// of a module that is done: its deep mark as it comes out now, if all under it is as its line says
    deep: Vec<Option<Digest>>,
    /// of a module that has a deep mark: whether its line, or one beneath it, states a hole
    over_a_hole: Vec<bool>,
    /// of a line that goes by its head: where the walk has found its file
    lies: crate::hash::Map<u32, ReadFrom>,
    /// what [`Source::bind`] answers, once that is known
    fixed: Vec<Option<bool>>,
    /// the lines to which the walk in hand gave a deep mark, the lower first; [`Source::walk`] empties it
    open: Vec<u32>,
}

/// What a line says of its module ([`crate::artifact::Says`]), read as the head's lines are read.
#[derive(Clone, Default)]
struct Said {
    notes: Vec<crate::artifact::NotedDecl>,
    unused: Vec<Span>,
    warnings: Vec<crate::scope::HeaderWarning>,
    tactic_calls: Option<Vec<TacticCall>>,
    /// of a module that was stopped; of any other, [`Line::walked`] has it
    walked: Vec<crate::scope::Walked>,
    handles: Vec<crate::span::Handle>,
    /// The rows of the axioms that the module declares, from its file's `axioms` line. With `skipped`, `holes` and `resting` below they are all the rows that a run has of a module which
    /// it takes from the cache.
    axioms: Vec<DeclReport>,
    /// [`ModuleReport::rests_on`]
    rests_on: Vec<super::RestedOn>,
    /// The rows of its declarations that were plainly skipped. Where there is one, the module was not admitted whole, and stands so: refused as it was judged.
    skipped: Vec<DeclReport>,
    /// In a run under `--allow-holes`: the rows of its declarations that stand in by their signatures, goals and all; and what its declarations rest on that has no body.
    holes: Vec<DeclReport>,
    resting: Vec<crate::incr::reuse::Resting>,
    stopped: Option<ElabError>,
}

/// What a check's answer says, beside their reports, of the roots that stood.
#[derive(Default)]
pub(super) struct Stood {
    /// those whose files name a native extension ([`LibraryChecked::cached_with_natives`])
    pub(super) with_natives: crate::hash::TextSet<String>,
    pub(super) names: Vec<String>,
    /// of each of them ([`LibraryChecked::imports`])
    pub(super) imports: Imports,
}

/// A module that stands as judged, or holds, and is in the graph all the same, since something that is visited reaches it. Its file is not read until something is asked of it, nor is its plug-in asked to make it: the graph
/// has it from its line. Only a text is so, a part, or a module that can be opened late ([`DepGraph::to_open_late`]); and only one that lends no syntax, states no axiom and no hole, rests on no hole of which its line does not tell, and was admitted whole over files that were.
pub(super) struct Unread {
    /// of its checked file: the content hash; and how long the head is, with [`crate::artifact::seal_of`] the file
    pub content: String,
    /// [`below::Stated::tie`]
    pub tie: String,
    /// (Of a part: 0, and the word that stands for its table.)
    pub head: (usize, Box<[u8]>),
    /// of a hashed file: [`below::Stated::sum`], as it was when the file was judged
    pub list: u128,
    /// It does not stand, but holds ([`above`]): it has been judged in this run.
    pub held: bool,
    /// [`crate::artifact::Head::passes`]
    pub passes: Vec<Row>,
    /// its children are not given, and its text declares none
    pub no_mod_line: bool,
    /// whether it can be opened late
    pub waits: bool,
    /// whether its plug-in gives it tactics
    tactics: bool,
    /// its plug-in fills it, so the graph does not go by its text
    pub filled: bool,
    /// [`Line::by_its_head`]
    pub by_its_head: bool,
    /// the imports to which no line leads that is used
    pub idle: crate::hash::TextSet<String>,
    /// the modules that it only looked at
    pub saw: Vec<String>,
    /// where the file lies; `None`: it is a part
    pub at: Option<ReadFrom>,
    /// where a part is read
    pub parts: Option<std::sync::Arc<tree::Parts>>,
    /// which of [`Front::sources`] has its line, and under which number
    line: (usize, u32),
    /// its report, until its turn
    pub report: Option<Box<ModuleReport>>,
    /// the head of its file, once asked for; `None`: it is not the head that was judged
    file: std::cell::OnceCell<Option<CachedFile>>,
}

impl Unread {
    /// What the line of such a module states, a line of text for each thing.
    fn stated(
        head: crate::artifact::Head<'_>,
        bytes: &[u8],
        (list, waits, tactics): (u128, bool, bool),
    ) -> Option<String> {
        let (length, sum) = match head.part() {
            Some(_) => (0, head.tables()[0].clone()),
            None => (bytes.len(), below::mark_of(bytes)?.replace('\n', "\t")),
        };
        let content = head.content();
        let mut all = format!("{list}\n{waits}\n{tactics}\n{content}\n{length}\n{sum}");
        for row in head.passes() {
            let (kind, name) = match &row.denotes {
                Denotes::Item(name) => ('i', &**name),
                Denotes::Module(name) => ('m', &**name),
                Denotes::AMember => ('c', ""),
            };
            let (public, spelling) = (u8::from(row.public), &row.spelling);
            let gives = row.gives.as_deref().unwrap_or_default();
            all.push_str(&format!("\n{public}{kind}{spelling}\t{name}\t{gives}"));
        }
        Some(all)
    }

    fn read(stated: &str, at: Option<ReadFrom>, line: (usize, u32)) -> Option<Unread> {
        let mut lines = stated.split('\n');
        let list = lines.next()?.parse().ok()?;
        let waits = lines.next()?.parse().ok()?;
        let tactics = lines.next()?.parse().ok()?;
        let content = lines.next()?.to_string();
        let (length, sum) = (lines.next()?.parse().ok()?, lines.next()?);
        (at.is_none() == (length == 0)).then_some(())?;
        let row = |line: &str| {
            let (spelling, rest) = line.get(2..)?.split_once('\t')?;
            let (name, gives) = rest.split_once('\t')?;
            let (spelling, public) = (spelling.to_string(), line.starts_with('1'));
            let gives = (!gives.is_empty()).then(|| gives.to_string());
            Some(match line.as_bytes()[1] {
                b'c' => Row::covers(spelling, public),
                kind => Row::new(spelling, name.into(), public, kind == b'm').giving(gives),
            })
        };
        Some(Unread {
            content,
            tie: String::new(),
            head: (length, sum.replace('\t', "\n").into_bytes().into()),
            list,
            held: false,
            passes: lines.map(row).collect::<Option<_>>()?,
            no_mod_line: false,
            waits,
            tactics,
            filled: false,
            by_its_head: false,
            idle: Default::default(),
            saw: Vec::new(),
            at,
            parts: None,
            line,
            report: None,
            file: Default::default(),
        })
    }

    /// Which of [`Front::sources`] has its line.
    pub(super) fn source(&self) -> usize {
        self.line.0
    }

    /// Of a part: the word that stands for its table.
    pub(super) fn table_of_a_part(&self) -> Option<&str> {
        let word = self.at.is_none().then_some(self.head.1.trim_ascii_end())?;
        std::str::from_utf8(word).ok()
    }

    /// The head of the file of the module `name`, if it is the head that was judged; or its part.
    pub(super) fn file(&self, name: &str) -> Option<&CachedFile> {
        let read = || {
            let Some(at) = &self.at else {
                let part = self.parts.as_ref()?.of(name)?.ok()?;
                return (part.1.content == self.content).then_some(CachedFile::Part(part));
            };
            (CachedFile::read(at, true, false).ok()).filter(|file| {
                matches!(file, CachedFile::Head(head, _) if head.len() == self.head.0 && head.starts_with(&self.head.1))
            })
        };
        self.file.get_or_init(read).as_ref()
    }
}

/// The parts of the graph that are read once the loop is over.
struct Graph<'g> {
    mods: &'g [DepModule],
    index: &'g ByName,
    order: &'g [usize],
}

pub(super) struct Front {
    /// First the run's own record, which it writes when the loop is over. Then, in a run under `--allow-holes`, the plain records that it can read: that of the cache's own directory and
    /// those of the directories below, in their order. In a run without the flag, the flag's record in the cache's own directory. A root stands by the first that lets it.
    sources: Vec<Source>,
    now: Now,
    /// By the own record's numbers, of a module that is no root: whether it has been asked ([`Front::stands_below`]).
    lower: Vec<bool>,
    /// by the same numbers: what [`Front::beneath_the_steps`] has met. It is kept between calls, since what the walk starts from only grows.
    beneath: std::cell::RefCell<Vec<bool>>,
    /// the roots' whole names, in the order given; `None`: it names nothing
    roots: Vec<Option<String>>,
    above: above::Above,
    roots_may: RootsMay,
    /// an attempt before this one was given up
    again: bool,
    /// If the key has the lower steps' sums: those sums. The inner `None`: a step ran while the key was made.
    sums: Option<Option<Vec<Vec<u8>>>>,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum RootsMay {
    StandOrWait,
    Stand,
    /// They are to be printed, so they are filled, and only what lies beneath them can be left unread.
    Neither,
}

impl Found {
    /// What the line of the module `k` says of it. `Some(None)`: nothing. `None`: it cannot be read, the module's text cannot be had, of which its places are places, or it lacks goals or calls of tactics that the caller wants.
    fn said(
        (k, is_root): (u32, bool),
        record: &Record,
        now: &mut Now,
        resolve: &mut Resolve<'_>,
    ) -> Option<Option<Said>> {
        let name = record.name(k);
        let says = record.rest(k)?.says;
        if let Some(kept) = KeptStop::read(says) {
            now.texts.insert(name.to_string(), resolve.read(name).ok()?);
            return Some(Some(Said {
                stopped: Some(kept.stopped),
                walked: kept.walked,
                handles: kept.handles,
                ..Default::default()
            }));
        }
        let Some(
            [
                noted,
                unused,
                warnings,
                handles,
                axioms,
                rests_on,
                skipped,
                holes,
                resting,
                tactics,
            ],
        ) = says
        else {
            return (!(now.lists_tactics)(name)).then_some(None);
        };
        let resting = resting.split(BEHIND_THE_ROWS).next()?;
        let numbers = |line: &str| -> Option<Vec<u32>> {
            line.split_whitespace().map(|w| w.parse().ok()).collect()
        };
        let (unused, handles) = (numbers(unused)?, numbers(handles)?);
        let none = |list: &str| list == "[]" || list.is_empty();
        // (the text is wanted only for what is shown at a place in it)
        let placed = !(unused.is_empty()
            && [noted, warnings, axioms, skipped, holes, resting, tactics]
                .into_iter()
                .all(none));
        if placed && !now.texts.contains_key(name) && !is_absent(name, resolve) {
            now.texts.insert(name.to_string(), resolve.read(name).ok()?);
        }
        let src = now.texts.get(name).map_or("", |text| &*text.src);
        let said = Said {
            notes: crate::artifact::NotedDecl::parse_line(noted).ok()?,
            unused: (unused.len().is_multiple_of(2)).then(|| {
                (unused.as_chunks::<2>().0.iter())
                    .map(|at| Span {
                        start: at[0],
                        end: at[1],
                    })
                    .collect()
            })?,
            warnings: match none(warnings) {
                true => Vec::new(),
                false => crate::artifact::warnings_of_json(warnings)?,
            },
            tactic_calls: match tactics.is_empty() {
                true => (!(now.lists_tactics)(name)).then_some(None)?,
                false => Some(TacticCall::read(tactics)?),
            },
            walked: Vec::new(),
            axioms: match none(axioms) {
                true => Vec::new(),
                false => crate::artifact::axioms_on(axioms, src, handles.len()).ok()?,
            },
            rests_on: crate::artifact::rested_on(rests_on).ok()?,
            skipped: match none(skipped) {
                true => Vec::new(),
                false => crate::artifact::skipped_on(skipped, src, handles.len()).ok()?,
            },
            holes: match none(holes) {
                true => Vec::new(),
                false => crate::artifact::holes_on(holes, src, handles.len()).ok()?,
            },
            resting: crate::incr::reuse::decode_resting(resting, src, handles.len())?,
            handles: handles.into_iter().map(crate::span::Handle).collect(),
            stopped: None,
        };
        let mut goals = (said.skipped.iter().chain(&said.holes)).flat_map(|d| &d.goals);
        let serves = !(goals.any(|g| g.counted) && (now.shows_goals)(name, is_root));
        serves.then_some(Some(said))
    }

    fn holds(&mut self, k: u32, record: &Record, now: &mut Now, resolve: &mut Resolve<'_>) -> bool {
        if let Some(known) = self.holds[k as usize] {
            return known;
        }
        let name = record.name(k);
        let was = record.mark(k);
        let mark = match now.marks.get(name).filter(|_| now.shared) {
            Some(known) => *known,
            None => {
                let (mark, text) = mark_now(name, resolve).unzip();
                if now.shared {
                    now.marks.insert(name.to_string(), mark);
                }
                // (a text whose mark is not the line's is of use only to another record's walk)
                if let Some(text) = text.flatten().filter(|_| now.shared || mark == was) {
                    now.texts.insert(name.to_string(), text);
                }
                mark
            }
        };
        let holds = mark.is_some() && mark == was;
        self.holds[k as usize] = Some(holds);
        holds
    }

    fn shape(
        &mut self,
        name: &str,
        record: &Record,
        now: &mut Now,
        resolve: &mut Resolve<'_>,
    ) -> Option<Digest> {
        if let Some(known) = now.shape.get(name) {
            return *known;
        }
        let line = record.number(name).filter(|&k| record.has_a_line(k));
        let shape = match resolve.children_given(name) {
            Some(given) => Some(shape_of(true, given)),
            None if is_absent(name, resolve) => Some(shape_of(false, Vec::new())),
            // (a text's `mod` lines stand under its mark; children that were given, and are given no more, do not)
            None => match line.filter(|&k| {
                self.holds(k, record, now, resolve)
                    && record.rest(k).is_some_and(|line| !line.given)
            }) {
                Some(k) => record.shape(k),
                // (another text than the line's, or a module that paths only go through, which has no line: its header is read)
                None => declared_by(name, now.stack, resolve).map(|mods| shape_of(false, mods)),
            },
        };
        now.shape.insert(name.to_string(), shape);
        shape
    }

    /// The deep mark of `k`, all of whose edges are done. `as_recorded`: over the deep marks that the lines of those edges state, and not over those that have come out now.
    fn deep_of(
        &mut self,
        (k, as_recorded): (u32, bool),
        key: &Digest,
        record: &Record,
        now: &mut Now,
        resolve: &mut Resolve<'_>,
    ) -> Option<Digest> {
        let line = record.rest(k)?;
        let lost = KeptStop::read(line.says).map(|kept| {
            let mut shape =
                |of: &str, resolve: &mut Resolve<'_>| self.shape(of, record, now, resolve);
            what_is_at((&kept.lost, record.name(k)), resolve, &mut shape)
        });
        let (head, length) = (line.below.filter(|_| line.by_its_head))
            .map(|head| (head, line.bytes))
            .unzip();
        if let Some(head) = head {
            let (at, bytes) = now.met_first(record.name(k), true)?;
            // (it is forgiven nothing where it is no step's)
            at.is_a_steps(&now.plain, record.name(k)).then_some(())?;
            (Some(bytes) == length && at.is_marked(head)).then_some(())?;
            self.lies.insert(k, at);
        }
        let mut above = Vec::new();
        for ancestor in ancestors(record.name(k)) {
            above.push(self.shape(ancestor, record, now, resolve)?);
        }
        let own = self.shape(record.name(k), record, now, resolve)?;
        let mut below = Vec::new();
        self.over_a_hole[k as usize] = line.says.is_some_and(|says| !says[7].is_empty());
        for (to, edge) in record.edges(k) {
            self.over_a_hole[k as usize] |= edge != Edge::Child && self.over_a_hole[to as usize];
            below.push(match edge {
                Edge::Child => Err(self.child(k, to, record, resolve)?),
                _ if as_recorded => Ok(record.deep(to)?),
                _ => Ok(self.deep[to as usize]?),
            });
        }
        Some(crate::judged::deep(
            key,
            record.name(k),
            &with_its_file(record.mark(k)?, line.face.content, head.or(lost.as_deref())),
            &own,
            above.into_iter(),
            below.into_iter(),
        ))
    }

    /// The name of `to`, a child that `k` declares, if it can be had.
    fn child<'r>(
        &self,
        k: u32,
        to: u32,
        record: &'r Record,
        resolve: &mut Resolve<'_>,
    ) -> Option<&'r str> {
        let child = record.name(to);
        let there = self.holds[to as usize] == Some(true)
            || resolve.mounts(record.name(k)).child(child).is_some()
            || (resolve.named_whole(child).is_ok_and(|whole| whole == child)
                && resolve.no_module(child).is_none());
        there.then_some(child)
    }

    /// Walks from `root` down the record's lines, each module after what its line imports.
    fn walk(
        &mut self,
        root: u32,
        key: &Digest,
        record: &Record,
        now: &mut Now,
        resolve: &mut Resolve<'_>,
    ) {
        if self.met[root as usize] != 0 {
            return;
        }
        self.met[root as usize] = 1;
        let mut stack: Vec<(u32, u32)> = vec![(root, 0)];
        while let Some(&(k, next)) = stack.last() {
            let moved = next == 0 && !self.holds(k, record, now, resolve);
            match record.edge(k, next).filter(|_| !moved) {
                Some((to, edge)) => {
                    stack.last_mut().expect("not empty").1 += 1;
                    if edge != Edge::Child && self.met[to as usize] == 0 {
                        self.met[to as usize] = 1;
                        stack.push((to, 0));
                    }
                }
                None => {
                    if !moved {
                        self.deep[k as usize] = self.deep_of((k, false), key, record, now, resolve);
                        (self.open).extend(self.deep[k as usize].map(|_| k));
                    }
                    self.met[k as usize] = 2;
                    stack.pop();
                }
            }
        }
    }
}

impl Front {
    /// Reads the records that the run goes by ([`Front::sources`]), and finds which of `roots` stand, or wait if they may ([`above`]). Gives with it the roots that the checking loop is to be asked for at first, as they
    /// were given; and, by their whole names, the modules that the standing roots' lines lead to and that are no roots, which are judged as ever, and those that are fetched.
    pub(super) fn new(
        roots: &[String],
        as_written: bool,
        (cache, lower, carried): (&Cache, &Lower, &[Vec<u8>]),
        (opts, roots_may, again): (&CheckOptions, RootsMay, bool),
        resolve: &mut Resolve<'_>,
    ) -> (Front, Vec<String>, [Vec<String>; 2]) {
        let own = match opts.allow_holes {
            true => Of::WithHoles,
            false => Of::Plain,
        };
        let steps = || lower.steps().map(|it| it.0);
        let sums = (!resolve.plugins().absent().is_empty()).then(|| {
            let sums = below::sums_of(steps());
            carried_with(|| sums.clone(), resolve).filter(|again| carried.starts_with(again))?;
            sums
        });
        let tables: Vec<String> = opts.passes.iter().map(|it| it.mark()).collect();
        let mut sources = vec![Source::over(
            Record::read_of(&cache.dir, own),
            (key((opts, carried), resolve, opts.allow_holes), &tables),
            None,
        )];
        if opts.allow_holes {
            let plain = key((opts, carried), resolve, false);
            // (the directory of an archive is not looked at)
            let below = opts.cache_below.iter().filter(|b| b.archive.is_none());
            let dirs = std::iter::once(&cache.dir).chain(below.map(|b| &b.dir));
            for dir in dirs.filter(|dir| dir.join(Of::Plain.file()).is_file()) {
                let record = Record::read_of(dir, Of::Plain);
                sources.push(Source::over(record, (plain, &tables), Some(dir.clone())));
            }
        } else if cache.judged_with_holes_path().is_file() {
            let record = Record::read_of(&cache.dir, Of::WithHoles);
            let theirs = key((opts, carried), resolve, true);
            sources.push(Source::over(
                record,
                (theirs, &tables),
                Some(cache.dir.clone()),
            ));
        }
        // (An attempt was given up for [`Front::had_its_turn`] or [`Front::was_raced`]. This one walks no line, so no deep mark comes out: each module has its turn, or holds: [`above`].)
        if again {
            sources.truncate(1);
            sources[0].found.met.fill(2);
        }
        let plain = lower.plain();
        // (over parts a step's file goes before a plain directory's, as in the graph)
        let lower = match resolve.plugins().absent().is_empty() {
            true => lower.clone(),
            false => lower.with_last(|b| plain.contains(&b.dir)),
        };
        let mut now = Now {
            shared: sources.len() > 1,
            marks: Default::default(),
            texts: Default::default(),
            shape: Default::default(),
            children: Default::default(),
            places: (cache.clone(), lower),
            plain,
            listed: Default::default(),
            second_places: !opts.allow_holes,
            shows_goals: opts.shows_goals,
            lists_tactics: opts.lists_tactics,
            stack: opts.limits.stack,
            ids: Ids::with_room_for(sources[0].record.names()),
        };
        let names: Vec<Option<String>> = (roots.iter())
            .map(|root| match as_written {
                true => resolve.resolve(None, root).ok(),
                false => Some(root.clone()),
            })
            .collect();
        // (the walks below, or the visits, ask as a rule for the text of all that the roots' lines lead to)
        let record = &sources[0].record;
        let mut todo = Vec::from_iter(names.iter().flatten().filter_map(|it| record.number(it)));
        let (mut met, mut led_to) = (vec![false; record.names()], Vec::new());
        while let Some(k) = todo.pop().filter(|_| !again) {
            if !std::mem::replace(&mut met[k as usize], true) {
                led_to.push(record.name(k));
                todo.extend(
                    record
                        .edges(k)
                        .filter(|it| it.1 != Edge::Child)
                        .map(|it| it.0),
                );
            }
        }
        tree::read_ahead(led_to.into_iter(), resolve, cache.threads);
        let mut asked = Vec::new();
        for (root, name) in roots.iter().zip(&names) {
            let (mut known, mut named_before) = (false, false);
            for s in &mut sources {
                s.roots_are_made = roots_may == RootsMay::Neither;
                s.in_hand = name.as_deref().and_then(|name| s.record.number(name));
                if let Some(k) = s.in_hand {
                    known = true;
                    named_before |= std::mem::replace(&mut s.is_root[k as usize], true);
                }
            }
            let Some(name) = name.as_deref().filter(|_| known) else {
                asked.push((root.clone(), None));
                continue;
            };
            // (a root that is named twice, or in two spellings, is one module)
            if named_before {
                continue;
            }
            if roots_may == RootsMay::Neither
                || !(sources.iter_mut())
                    .any(|s| s.lets_stand(name, &mut now, opts.allow_holes, resolve))
            {
                asked.push((root.clone(), sources[0].in_hand));
            }
        }
        // What the roots that STAND lead to and is no root. (Their lines hold, and so do all the lines beneath them. What a root that is asked for reaches, the loop finds by itself: its line
        // may be stale, and lead to a module that nothing reaches any more.)
        let mut also: Vec<String> = Vec::new();
        for s in &mut sources {
            also.extend(s.leads_to(s.standing.clone(), &ByName::new()));
        }
        if sources.len() > 1 {
            also.sort();
            also.dedup();
        }
        let mut front = Front {
            lower: vec![false; sources[0].record.names()],
            beneath: Default::default(),
            sources,
            now,
            roots: names,
            above: Default::default(),
            roots_may,
            again,
            sums,
        };
        also.retain(|name| !front.stands_below(name, resolve));
        let record = &front.sources[0].record;
        let roots_wait = roots_may == RootsMay::StandOrWait;
        let may_wait = |k: &Option<u32>| k.filter(|&k| roots_wait && record.has_a_line(k));
        let wait: Vec<u32> = asked.iter().filter_map(|(_, k)| may_wait(k)).collect();
        front.wait(wait, resolve);
        let [enter, led_to, fetched] = front.settle(None, false, resolve);
        also.extend(led_to);
        let record = &front.sources[0].record;
        let mut wait: Set<u32> = front.above.roots.iter().copied().collect();
        (enter.iter().filter_map(|name| record.number(name))).for_each(|k| _ = wait.remove(&k));
        front.above.roots.retain(|k| wait.contains(k));
        asked.retain(|(_, k)| !k.is_some_and(|k| wait.contains(&k)));
        let asked: Vec<String> = asked.into_iter().map(|it| it.0).collect();
        // (The texts are for the reports of what stands; what is visited is read by the loop. With one record the others are left, as they ever were: to find them costs more than it saves.)
        if front.now.shared {
            let above = front.above.roots.iter().chain(&front.above.hold);
            let above = above.chain(front.above.waits.sorted());
            let above = above.map(|&k| front.sources[0].record.name(k));
            let stands: crate::hash::TextSet<&str> = (front.sources.iter())
                .flat_map(|s| s.standing.iter().map(|&k| s.record.name(k)))
                .chain(above)
                .collect();
            (front.now.texts).retain(|name, _| stands.contains(name.as_str()));
        }
        (front, asked, [also, fetched])
    }

    /// Whether the module `name` is no root and stands by the run's own record: over its file in a directory below ([`lets_stand_below`]), or as a part.
    fn stands_below(&mut self, name: &str, resolve: &mut Resolve<'_>) -> bool {
        let own = &mut self.sources[0];
        let settled = |&k: &u32| !own.is_root[k as usize] && !self.above.waits.contains(&k);
        let Some(k) = own.record.number(name).filter(settled) else {
            return false;
        };
        let asked = std::mem::replace(&mut self.lower[k as usize], true);
        if !asked && self.above.held.contains_key(&k) {
            own.standing.push(k);
        } else if !asked
            && ((own.record.rest(k)).is_some_and(|line| line.below.is_some())
                && lets_stand_below(name, resolve)
                || is_absent(name, resolve))
        {
            own.in_hand = Some(k);
            own.lets_stand(name, &mut self.now, true, resolve);
        }
        own.at.contains_key(&k)
    }

    /// The modules that stand as parts, or over hashed files of the lower steps. (One that holds above an edit is neither: a root's file lies in the cache's own directory, and [`Front::may_hold`] wants a lower one to go by its reads.)
    pub(super) fn of_the_steps(&self) -> impl Iterator<Item = &str> {
        (self.sources.iter()).flat_map(|s| s.of_the_steps.iter().map(|&k| s.record.name(k)))
    }

    /// A test of a module. First: whether it is among those, the lower modules to which waiting roots may lead, or what these reach by the run's own record. Second: whether a line of that
    /// record also leaves it unread, so that all its edges in the graph are among them too. Drop the test before the next call: it holds what was met.
    pub(super) fn beneath_the_steps(&self) -> impl Fn(&DepModule) -> [bool; 2] {
        let record = &self.sources[0].record;
        let mut met = self.beneath.borrow_mut();
        met.resize(record.names(), false);
        let steps = self.of_the_steps().filter_map(|it| record.number(it));
        let mut is_new = |k: &u32| !std::mem::replace(&mut met[*k as usize], true);
        let mut todo: Vec<u32> = (steps.chain(self.above.lower.iter().copied()))
            .filter(&mut is_new)
            .collect();
        while let Some(k) = todo.pop() {
            let edges = record.edges(k).filter(|it| it.1 != Edge::Child);
            todo.extend(edges.map(|it| it.0).filter(&mut is_new));
        }
        move |m| {
            let line = (m.unread.as_ref().map(|it| it.line)).filter(|it| it.0 == 0);
            let k = line.map(|it| it.1).or_else(|| record.number(&m.text.name));
            let met = k.is_some_and(|k| met[k as usize]);
            [met, met && line.is_some()]
        }
    }

    /// Whether the parts may be others than when the key was made. They are read as they are wanted, so what the run has read may not be what its key speaks of.
    /// `surely`: a folder that could not be held open does not count as moved.
    fn a_lower_step_has_run(&self, surely: bool) -> bool {
        let lower = &self.now.places.1;
        let now = || below::sums_of(lower.steps().map(|it| it.0));
        (self.sums.as_ref()).is_some_and(|then| {
            then.is_none() || !lower.folders_have_stayed(surely) || *then != now()
        })
