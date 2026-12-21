// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The session (spec §1.2): drives one surface file through the phases in declaration order —
//! lexing, layout, parsing, then scope checking group by group with each group's names entering
//! scope as they are declared, ahead of its admission where its syntax gives them — and keeps what the later consumers read: the laid-out tokens and
//! the concrete syntax (the formatter, the editor's tokens), the resolution table (spec §3.3:
//! go-to-definition and coloring), the table of declared names with their signatures as
//! written (hover; read off the syntax after the pass, `declared_signatures`), and the first
//! error, from one pass ([`check_with`]): its admitter,
//! `Elaborating`, elaborates each group against the kernel (spec §4) and submits it through the
//! kernel's front door, recording a status per declaration — a rejected or hole-bearing
//! declaration keeps its name in scope and its dependents are rejected as such (spec §1.2),
//! and a declaration group's scope error rejects that group the same way, while a lexical,
//! layout or parse error still stops the file where it is.

use std::ops::ControlFlow;

use crate::hash::{Map, Set};
use antt_text::atoms::Unmarked;
use antt_text::names::Made as MadeSegment;

use crate::artifact::AskedOutside;
use crate::ast::{GlobalId, ImplicitBinder};
use crate::cst::Cst;
use crate::message::{Parts, WhyNot};
#[allow(unused_imports)]
use crate::scope::ResKind;
use crate::scope::{
    Admit, Announced, FileId, GlobalKind, GlobalTable, Resolution, ScopeError, Scoped, ScopedKind,
    Scoper, Site, Toks,
};
use crate::span::Span;
use crate::token::{self, TokIx, Tokens, Trivium};
use crate::{layout, parse};
use antt_text::refusal::Refusal;
use antt_text::show::Home;

use std::sync::atomic::{AtomicU64, Ordering::SeqCst};

pub(crate) mod ahead;
mod below;
mod checking;
pub(crate) use below::Stated;
#[cfg(test)]
pub(crate) use checking::ListAhead;
pub mod entry;
mod fetched;
pub(crate) use fetched::ForLoads;
mod imported;
pub use imported::{Imported, Imports};
pub(crate) mod instances;
pub(crate) use found::{as_it_calls_itself, module as module_as_it_is_named};
pub mod native_walk;
pub mod operators;
mod record_use;
mod standing;
mod task;
mod to_come;
pub(crate) mod tree;
mod walks;
mod words;
use words::{found, stops, telling, unfolding_help};

mod admit;
mod checked;
mod checks;
mod declarations;
mod files;
mod functions;
mod graph;
mod groups;
mod held;
#[cfg(test)]
pub(crate) mod hooks;
pub(crate) mod host;
pub mod kernel;
mod options;
mod prelude;
mod recorded;
pub(crate) mod refining;
mod reports;
mod rests;
mod tactics;
mod texts;

use admit::*;
pub use checked::*;
pub use checks::*;
pub(crate) use files::*;
pub(crate) use functions::*;
pub(crate) use graph::*;
use groups::*;
pub use held::Held;
pub use options::*;
pub use prelude::*;
use recorded::*;
pub use reports::*;
pub use rests::*;
pub(crate) use stops::*;
pub use texts::*;

use crate::elab::around::Covered;
pub use below::{Archive, Below, FileBelow, HandedBack, Lent, Own};
pub(crate) use below::{Lower, ReadFrom};
#[cfg(test)]
pub(crate) use below::{lines_not_pub, part_names, parts_of};
use checking::elaborate_graph;
pub use record_use::{NotUsed, RecordFrom, RecordUse};
pub(crate) use standing::KeptRefusals;
#[cfg(test)]
pub(crate) use standing::MET_EARLIER;
pub use standing::have_moved;
pub(crate) use standing::room_for_terms;
use tree::Link;
pub use tree::afar::homes::{Reported, misses_a_name, tell_where_names_are};
pub(crate) use tree::afar::passed_on_beside;
pub use tree::{Child, Kept, afar::passed_on_below};
#[cfg(test)]
pub(crate) use walks::{Drawn, GIVEN};

/// What hover shows for each name a file declares (through `module _`, `mutual` and `private`;
/// inside `where` blocks too when `where_blocks`), by the declaring token's site: a signature,
/// or a data or record head, from its name through the end of its type; a constructor or field
/// as `c : T`. Behind it stands, in a comment, each head around it that binds what it may mention, as written, the outermost first, so that
/// the text explains its variables, and a signature's line is still text inside its block: `keep : A → A -- under module _ (A : Type 0)`. The heads are those of the `module _` blocks around the
/// declaration, and for a constructor or a field that of its `data` or `record`, if that has parameters.
/// All of it is read off the syntax alone, whether or not the file was scope-checked here.
fn declared_signatures(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    file: FileId,
    where_blocks: bool,
) -> Map<Site, String> {
    let comments = comments(toks);
    let site = |t: TokIx| Site {
        file,
        span: toks.span(t),
    };
    let text = |span: Span| one_line(src, &comments, &toks.layout_on_one_line(span), span);
    let head = |name: TokIx, ty| text(toks.span(name).join(cst.expr_span(toks, ty)));
    let sig = |name: TokIx, ty| {
        format!(
            "{} : {}",
            toks.written(src, name),
            text(cst.expr_span(toks, ty))
        )
    };
    let mut out = Map::default();
    // a head, from its keyword up to its `where`
    let from_to = |kw: TokIx, wh: TokIx| {
        text(Span {
            start: toks.span(kw).start,
            end: toks.span(wh).start,
        })
    };
    let under = |shown: String, around: &str, of: &str| match (around, of) {
        ("", "") => shown,
        ("", heads) | (heads, "") => format!("{shown} -- under {heads}"),
        _ => format!("{shown} -- under {around}; {of}"),
    };
    // (a worklist: blocks nest as deep as the text likes. With each declaration: the heads of the blocks around it, and where the innermost
    // was first opened)
    type Around = std::rc::Rc<str>;
    let below = |items: &[crate::cst::DeclId], around: &Around, within| -> Vec<_> {
        (items.iter().rev())
            .map(|d| (*d, Around::clone(around), within))
            .collect()
    };
    let mut work = below(&cst.file, &"".into(), None);
    let mut firsts = crate::hash::TextMap::default();
    while let Some((d, around, within)) = work.pop() {
        match cst.decl(d) {
            crate::cst::Decl::Sig { name, ty, .. } => {
                out.insert(site(*name), under(head(*name, *ty), &around, ""));
            }
            crate::cst::Decl::Data(dd) => {
                out.insert(site(dd.name), under(head(dd.name, dd.ty), &around, ""));
                let of = match dd.levels.is_some() || !dd.params.is_empty() {
                    true => from_to(dd.kw, dd.cons.kw),
                    false => String::new(),
                };
                for c in &dd.cons.items {
                    match c {
                        crate::cst::ConDecl::Con { names, ty, .. } => {
                            for &n in names {
                                out.insert(site(n), under(sig(n, *ty), &around, &of));
                            }
                        }
                        crate::cst::ConDecl::Fixity(_) => {}
                    }
                }
            }
            crate::cst::Decl::Record(rd) => {
                out.insert(site(rd.name), under(head(rd.name, rd.ty), &around, ""));
                let of = match rd.levels.is_some() || !rd.params.is_empty() {
                    true => from_to(rd.kw, rd.fields.kw),
                    false => String::new(),
                };
                for f in &rd.fields.items {
                    match f {
                        crate::cst::FieldDecl::Field { name, ty, .. } => {
                            out.insert(site(*name), under(sig(*name, *ty), &around, &of));
                        }
                        crate::cst::FieldDecl::Fixity(_) => {}
                    }
                }
            }
            crate::cst::Decl::Mutual(b) => work.extend(below(&b.items, &around, within)),
            crate::cst::Decl::Module {
                kw,
                underscore,
                name,
                again,
                levels,
                params,
                body,
                ..
            } => {
                // (a module's name leads to the file's start, and shows this line; one that a host states has no text)
                let line = underscore.is_none().then(|| from_to(*kw, body.kw));
                if let Some(line) = line.filter(|it| !it.is_empty()) {
                    let span = Span::new(0, 0);
                    out.insert(Site { file, span }, line);
                }
                // (the first opening of a named block has the types)
                let own = (*kw, body.kw, levels.is_some() || !params.is_empty());
                let (kw, wh, binds) = match name.map(|it| (within, toks.text(src, it))) {
                    Some(it) if again.is_empty() => *firsts.entry(it).or_insert(own),
                    it => it.and_then(|it| firsts.get(&it).copied()).unwrap_or(own),
                };
                // (blocks nested without end would else cost the square of their depth: past the bound the inner heads are left out, and a mark says so)
                let inside: Around = match from_to(kw, wh) {
                    // (a head that binds nothing explains nothing)
                    _ if !binds => around,
                    _ if around.ends_with(HEADS_LEFT_OUT) => around,
                    head if around.is_empty() => head.into(),
                    head if around.len() + head.len() > HEADS_SHOWN => {
                        format!("{around}; {HEADS_LEFT_OUT}").into()
                    }
                    head => format!("{around}; {head}").into(),
                };
                work.extend(below(&body.items, &inside, Some(kw)));
            }
            crate::cst::Decl::Marked { inner, .. } => work.push((*inner, around, within)),
            crate::cst::Decl::Def { wh: Some(b), .. } if where_blocks => {
                work.extend(below(&b.items, &around, within));
            }
            // (it stands for the `mod … where` line)
            crate::cst::Decl::Use(crate::cst::UseDecl {
                kw,
                applied: Some(it),
                ..
            }) if it.rest.is_some() => {
                let span = Span::new(0, 0);
                let (start, end) = (toks.span(*kw).end, toks.span(it.close).end);
                let line = || match text(Span { start, end }) {
                    applied if applied.is_empty() => applied,
                    applied => format!("use {applied}"),
                };
                out.entry(Site { file, span }).or_insert_with(line);
            }
            crate::cst::Decl::Def { .. }
            | crate::cst::Decl::Fixity(_)
            | crate::cst::Decl::Unfolding { .. }
            | crate::cst::Decl::Use(_)
            | crate::cst::Decl::Mod { .. }
            | crate::cst::Decl::Open(_) => {}
            // (what hovering a set's name shows: its declaration as written)
            crate::cst::Decl::Ruleset { kw, name, list, .. } => {
                out.insert(
                    site(*name),
                    text(toks.span(*kw).join(cst.expr_span(toks, *list))),
                );
            }
            crate::cst::Decl::Bundle { kw, name, last, .. } => {
                out.insert(site(*name), text(toks.span(*kw).join(toks.span(*last))));
            }
        }
    }
    out
}

/// How many bytes of the heads of `module _` blocks [`declared_signatures`] puts behind a declaration, at most. The outermost head is shown whatever
/// its length.
const HEADS_SHOWN: usize = 4096;

/// What stands for the heads that it leaves out.
const HEADS_LEFT_OUT: &str = "…";

/// The comment spans among a file's trivia, in source order.
pub(crate) fn comments(toks: &Tokens) -> Vec<Span> {
    toks.trivia
        .iter()
        .filter_map(|t| match t {
            Trivium::Comment(c) => Some(*c),
            Trivium::Blank(_) => None,
        })
        .collect()
}

/// The source under `span` on one line: comments (given in source order) left out and each run
/// of whitespace, line breaks included, a single space — a signature written over several lines
/// hovers as one. A quoted text keeps its blanks: it would else be another text. `marks`: [`Tokens::layout_on_one_line`].
pub fn one_line(src: &str, comments: &[Span], marks: &[(u32, &str)], span: Span) -> String {
    // (what a host built stands in no text)
    if !span.holds_in(src) {
        return String::new();
    }
    let mut kept = String::new();
    let mut pos = span.start;
    let first = comments.partition_point(|c| c.start < span.start);
    let comments = comments[first..].iter().take_while(|c| c.end <= span.end);
    let marks = marks.iter().map(|(at, mark)| (*at, *at, *mark));
    let mut cuts: Vec<_> = marks
        .chain(comments.map(|c| (c.start, c.end, " ")))
        .collect();
    cuts.sort_by_key(|cut| cut.0);
    for (from, to, put) in cuts {
        kept.push_str(&src[pos as usize..from as usize]);
        kept.push_str(put);
        pos = to;
    }
    kept.push_str(&src[pos as usize..span.end as usize]);
    let (kept, mut line, mut at) = (kept.trim(), String::new(), 0);
    while let Some(c) = kept[at..].chars().next() {
        // (what is a quoted text goes by the lexer's own rule)
        let quoted = (c == '"').then(|| antt_text::quoted::extent(&kept[at..]));
        let byte = || Some(crate::token::byte_at(kept, at)?.0 - at);
        if let Some(len) = byte().or(quoted.flatten()) {
            line.push_str(&kept[at..at + len]);
            at += len;
            continue;
        }
        at += c.len_utf8();
        match c.is_whitespace() {
            true if line.ends_with(' ') => {}
            true => line.push(' '),
            false => line.push(c),
        }
    }
    line
}

use antt_terms::Globals;
use antt_terms::globals::TaskCost;
use antt_terms::store::Tables;

use crate::elab::OfTheHeader;
use crate::elab::error::{CutShort, ElabError, ElabErrorKind, Limit};
use crate::elab::{Filled, Gather, Global, Goal, Info, KernelRef, Table, Took};
use crate::report::CaughtDuring::{
    self, AHolesNormalForm, ASidesNormalForm, ItsOwnRun, Recording, ShowingAComparison,
};
use crate::report::{Note, NoteKind};

/// The built-in prelude's declarations as the kernel knows them (spec §1.4): elaborated before
/// every file from `prelude/Prim.antt`, visible unqualified (shadowable) and as `Prim.…` in the
/// kernel. The compiler of matches builds its index equations from these (matches §7, §6.7).
#[derive(Clone, Copy, Debug)]
pub struct Prim {
    pub id: antt_terms::syntax::SortRef,
    pub refl: antt_terms::syntax::ConRef,
    pub j: antt_terms::syntax::DefId,
    pub j_sym: antt_terms::syntax::DefId,
    pub tr: antt_terms::syntax::DefId,
    /// `coe` under a name, which `rw` and `simp` write
    pub coerced: antt_terms::syntax::DefId,
    /// `Unit {ℓ}`, the record with no fields (its element is `record {}`; `Prim.tt` names it)
    pub unit: antt_terms::syntax::RecordId,
    pub dec: antt_terms::syntax::SortRef,
}

/// The prelude's source, and the file id its sites carry (no file on disk).
pub const PRIM_SRC: &str = include_str!("../prelude/Prim.antt");
pub const PRIM_FILE: FileId = FileId(u32::MAX);
/// The built-in prelude's module name: open in every file, importable as itself, never a library's.
pub const PRIM_MODULE_NAME: &str = "Prim";
/// the kernel-side prefix of every prelude name
pub(crate) const PRIM_PREFIX: &str = "Prim.";
/// [`antt_text::show::ROOT_WORD`]: `package.lib.M.x` reads `lib` among the libraries alone, whatever the file binds.
/// It is a reserved word like any other: a thing so named is written `«package»`.
pub const ROOT_WORD: &str = antt_text::show::ROOT_WORD;

/// The built-in module `Prim.Axiom` (prelude/Axiom.antt; docs/elaborator/s1 §1.4): the classical
/// principles, their statements and the axioms `lem` and `ac`. Elaborated right after the prelude
/// into every session, under the kernel prefix `Prim.Axiom.`, but NOT open: a file writes
/// `use Prim.Axiom.{lem}`. No file on disk, like `Prim`.
pub const AXIOM_SRC: &str = include_str!("../prelude/Axiom.antt");
pub const AXIOM_MODULE_NAME: &str = "Prim.Axiom";
const AXIOM_PREFIX: &str = "Prim.Axiom.";
const AXIOM_FILE: FileId = FileId(u32::MAX - 3);
/// The axioms of [`AXIOM_MODULE_NAME`], by their whole names. The kernel of every session of this crate holds them with no body, and no module's report has a
/// row for them: [`axioms_rested_on`] names them where something rests on them.
pub const BUILT_IN_AXIOMS: [&str; 2] = ["Prim.Axiom.lem", "Prim.Axiom.ac"];

/// The prefix of every native extension's module name (`Prim.Native.Nat`;
/// `antt_terms::native::NativeExtension::module`). Such a module's text ships with its extension.
/// It is elaborated after `Prim.Axiom` into a session that enables the extension. A file names it by a
/// `use` line or by its path.
pub const NATIVE_MODULE_PREFIX: &str = "Prim.Native.";

/// What [`walk_antt`] will not pass over, each with the directory it stands in.
#[derive(Default)]
struct Refused {
    /// names that cannot be read by eye
    unreadable: Vec<(std::path::PathBuf, String)>,
    /// links that lead to no file, and what is named `X.antt` and is no file
    no_files: Vec<(std::path::PathBuf, String)>,
}

/// Why the declarations of a module, or of several together, are not all admitted.
#[derive(Clone, Copy, Default)]
struct Unadmitted {
    /// some declaration has an error, hole or undetermined implicit that may be the user's
    user: bool,
    /// some declaration was rejected by a bug in antt ([`DeclReport::antt_bug`]), or one stopped a file or module
    antt: bool,
    /// some declaration could not be checked because the run had too little memory, or stack; or because a task may
    /// hold no more, or take no more steps
    memory: bool,
    stack: bool,
    memory_limit: bool,
    step_limit: bool,
    no_body: bool,
    /// the file is no module of a library, and was not checked
    no_module: bool,
}

#[cfg(test)]
thread_local! {
    static PLANTED: std::cell::RefCell<Option<Fault>> = const { std::cell::RefCell::new(None) };
    /// [`FaultAt::Once`] has fired
    static FIRED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Of an import whose check had stopped: by what, and where it began ([`WhyNot::Stopped`]).
struct StoppedBelow {
    by: crate::message::StoppedBy,
    bottom: std::sync::Arc<crate::message::Bottom>,
}

#[cfg(test)]
thread_local! {
    /// Test hook: the module of this name counts as one whose header, read by itself, is not that of its parsed text. That is a
    /// bug in antt which stops the module.
    pub(crate) static HEADER_TAKEN_FOR_ANOTHER: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
    /// Test hook: a module whose own mark holds stands, whatever has become of what it reaches.
    pub(crate) static EVERY_LINE_HOLDS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test hook: the unfolding help takes no whole path for a name ([`DepGraph::whole_path_for_a_line`]), and spells out `use` lines as it once did.
    /// It still does so for a plug-in's module and for a module of another library that passes a definition on. The older tests of those lines are
    /// written over one plain library, and run under this hook.
    pub(crate) static THE_HELP_TAKES_NO_WHOLE_PATH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test hook: `on` of each [`WhyNot::Cycle`] that a mention in a term has closed on this thread ([`DepGraph::take_in_order`]). Such a reason is told in words alone so far, so no
    /// message shows it.
    pub(crate) static CYCLES_THAT_MENTIONS_CLOSE: std::cell::RefCell<Vec<Vec<String>>> = const { std::cell::RefCell::new(Vec::new()) };
    /// Test hook: how often the checking loop has gone through all that is left of the graph because an edge came or went.
    pub(crate) static ALL_WAS_GONE_THROUGH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Test hook: a planted fault in the writer's caller. A checked file's axioms line is made empty, whatever the module declares.
    pub(crate) static THE_AXIOMS_LINE_IS_DROPPED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Why a module stopped, or was not stopped and yet gets no checked file, where that says nothing against its text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum NotTheTexts {
    /// a limit was met ([`ElabError::at_a_limit`])
    Limit(Limit),
    /// antt met a bug of its own ([`ElabError::blames_antt`])
    Antt,
}

/// The tables a session holds once the prelude and an entry's imports are admitted, which the
/// entry's own `Elaborating` takes over ([`Elaborating::for_entry`]).
struct EntryTables {
    globals: Globals,
    table: Table,
    prim: Prim,
    signatures: Map<Site, String>,
}

/// What [`elaborate_graph`] hands back: the session with every module of the graph in it, one
/// report per module in elaboration order, each module's export set (or why it has none) by graph
/// index, and what hover shows of the modules' names, marked with the module's name: the written signatures of the modules that were
/// elaborated, and every module's tactics.
struct Elaborated {
    globals: Globals,
    table: Table,
    modules: Vec<ModuleReport>,
    done: Vec<Option<crate::scope::Loaded>>,
    signatures: Map<Site, String>,
    /// Under `record_info`: the modules that were loaded from the cache and have a text, by graph index. Such a module's text has not
    /// been parsed, so its signatures are not among `signatures`. Whoever wants them has it parsed ([`signatures_led_into`]).
    loaded_texts: Vec<usize>,
    /// why some module's RECORD PACK could not be put in the cache directory although its check
    /// made (or dropped) records: the first such failure (the directory and the operating
    /// system's error); a module's artifact failing likewise is its report's origin
    packs_unwritten: Option<String>,
    /// `Some` if a module that was left unopened could not be loaded when it was wanted ([`open_unopened`]): the loop
    /// ended there, and the caller starts over ([`check_modules_on`]). The module's name, and why
    start_over: Option<(String, crate::artifact::Refused)>,
    /// why the check cannot be made again: a file that this attempt wrote could not be removed
    left_behind: Option<String>,
    /// [`FirstAttempt::came_upon`]
    came_upon: Option<String>,
    /// the dotted names that were read as paths in the entry file's text when it was read with nothing elaborated, by which its edges stand
    /// ([`EntryText`]); `None`: there is no such text, or that reading was cut short
    entry_paths: Option<Vec<crate::scope::PathRead>>,
    /// the limit that cut that reading short, if one did ([`ByNamesAlone::cut_short`])
    entry_limit: Option<ElabError>,
    /// [`ByNamesAlone::unused`] of that reading
    entry_unused: Vec<Span>,
}

/// The entry file's text, for [`elaborate_graph`]. What it names by a path is known once it is read, which takes the tables of the modules on its
/// `use` lines. So the checking loop reads it with nothing elaborated when it has come to the end of the order, fetches what the paths lead
/// to, and goes on if modules have entered.
#[derive(Clone, Copy)]
struct EntryText<'s> {
    src: &'s str,
    module: &'s str,
    header: &'s tree::Header,
}

/// What the checking loop knows of the modules that it has come to, for whoever judges or writes a cached file.
struct SoFar<'a> {
    graph: &'a DepGraph,
    done: &'a [Option<crate::scope::Loaded>],
    /// per module, the content hash of the file that this run wrote or found valid
    content: &'a [Option<String>],
    cells: &'a [ViewHashes],
    table: &'a Table,
    globals: &'a Globals,
}

/// For each module of the graph the number that its definitions carry in the kernel, each before its own place in the module
/// (`antt_terms::globals::Def::unfold_rank`; [`numbered`]): where conversion meets two different definitions, it unfolds first the one whose module has the
/// greater number. The number is a function of the import graph beneath the module,
/// whatever else the session holds and in whatever order that came in: the module's layer (6 bits), its height over the modules that it imports (12), and
/// bits of a hash of its name, which tell two modules of one height apart. The layer is its library's over the
/// libraries that it depends on, and at least that of every module that it imports (under a resolver that goes by no project
/// there are no libraries). "Imports" leaves out a module that only `use` lines which nothing uses name ([`DepGraph::imports_used`]). So a module
/// stands above all whose items its own can mention ([`DepGraph::no_two_tie`]), and a file checked alone and its directory take the same steps.
///
/// A module's number is worked out when the checking loop comes to it ([`UnfoldRanks::come_to`]), and not for the whole graph beforehand:
/// only then is it known which modules its text names by a path ([`DepGraph::go_by_the_paths_read`]).
#[derive(Default)]
struct UnfoldRanks {
    /// by library of the project: its layer
    layers: Vec<u64>,
    /// (by name, the first of a name, as [`crate::project::Project::library`] finds it, which walks them all: too slow for each module)
    library_named: crate::hash::TextMap<String, usize>,
    /// the session's own library
    root: Option<usize>,
    /// by module, once the loop has come to it; a height of 0 says that it has not
    layer: Vec<u64>,
    height: Vec<u64>,
    rank: Vec<u64>,
}

/// Whose a row or a kernel item is ([`DepGraph::owners`]): a module's, by its number; the build's own (the prelude,
/// `Prim.Axiom`, the derivation library, a native extension's module); or nobody's, as an entry file's is.
#[derive(Clone, Copy)]
enum Whose {
    Module(usize),
    TheBuilds,
    Nobodys,
}

/// By which road a session goes: who elaborates the imports ([`elaborate_graph`]), whether the
/// entry file gathers, and whether modules are printed.
#[derive(Clone, Copy)]
enum Road<'c> {
    /// a plain check
    Alone,
    /// as `Alone`, for [`try_check_path_gathering`]: the entry file gathers what its [`Gather`] names, and the imports' record
    /// packs are left alone, as an editor's session leaves them
    Gathering(Gather),
    /// As `Alone`, for the text that [`try_check_path`] or [`try_check_with`] is given: the module of this name is made from its text, and its checked file is left as it is. So is the record of what was judged, whose lines
    /// serve the checks of folders.
    Named(&'c str, &'c OfTheNamed),
    /// As `Alone`, for [`print_modules`]. Each of `modules` that a plug-in fills is filled, with a printer, also where its checked file
    /// holds; that file is left as it is; and its print is left in `prints`, with its name.
    Printing {
        modules: &'c [String],
        prints: &'c PrintsSoFar,
        /// whether `prints` keeps no places or types ([`print_texts`])
        texts_alone: bool,
    },
}

/// What a check on [`Road::Named`] tells beside its reports.
#[derive(Default)]
struct OfTheNamed {
    /// whether imports go round in a cycle
    a_cycle: std::cell::Cell<bool>,
    /// under [`CheckOptions::record_info`], once its text has been walked
    for_the_editor: std::cell::RefCell<Option<ForTheEditor>>,
    /// what its text gathers, as on [`Road::Gathering`]
    gather: std::cell::Cell<Gather>,
    /// what is to be printed after the check, of what is listed
    wanted: Option<Wanted>,
    /// whether the editor keeps the session
    kept: std::cell::Cell<bool>,
    /// the text
    text: std::cell::RefCell<std::sync::Arc<str>>,
    /// for whoever may ask about more texts of the module
    more: Option<held::More>,
    /// then, once its text has been walked: its home, and what its last `ruleset` lists
    listed: std::cell::RefCell<Option<(Home, LastListed, SealedAs)>>,
}

/// What the last `ruleset` of a text lists, if that is one name.
type LastListed = Option<(Span, crate::ast::Head)>;

impl OfTheNamed {
    /// The home of the text, if something is to be printed for it after the check.
    fn home(&self) -> Option<Home> {
        let mut seen = self.for_the_editor.borrow_mut();
        let mut listed = self.listed.borrow_mut();
        let home = seen.as_mut().map(|it| &mut it.home);
        home.or(listed.as_mut().map(|it| &mut it.0))
            .map(std::mem::take)
    }

    fn has_handed_over(&self) -> bool {
        (self.more.as_ref()).is_some_and(held::More::has_handed_over)
    }

    /// Notes a cycle of `graph`, and says whether one has been noted. It stays noted where its edge is dropped later.
    fn notes_a_cycle(&self, graph: &DepGraph) -> bool {
        self.a_cycle
            .set(self.a_cycle.get() || graph.has_met_a_cycle());
        self.a_cycle.get()
    }
}

/// What fills the fields of these names of [`Checked`], and of its table.
#[derive(Default)]
struct ForTheEditor {
    home: Home,
    toks: Tokens,
    cst: Cst,
    info: Vec<Info>,
    filled: Vec<crate::elab::Filled>,
    resolutions: Vec<Resolution>,
    globs: Vec<crate::scope::GlobRead>,
    names_of_the_header: Vec<crate::scope::Brought>,
    signatures: Map<Site, String>,
    headers: Vec<tree::HeaderRead>,
}

/// What the checked file of a module that was not admitted whole says of the declarations that were not.
struct InPart {
    /// those that were plainly skipped ([`crate::incr::reuse::is_plainly_skipped`]): their reports are kept, and a later run says them again
    skipped: Vec<DeclReport>,
    /// the others, by their declared names: every run checks them anew
    refused: Vec<String>,
}

#[cfg(test)]
thread_local! {
    /// The modules of which this thread has compared the scope check that elaborates nothing with the real one ([`elaborate_graph`]).
    pub(crate) static COMPARED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// What a scope check of one text is given, whoever admits its groups ([`with_what_it_is_given`]).
struct Given<'s> {
    /// the module that the text is
    module: &'s str,
    /// [`crate::plugin::Supplied::keeps_its_imports`]
    keeps_its_imports: bool,
    header: &'s tree::Header,
    /// [`DepGraph::begun_with`]'s marks, with the built-in modules that the text names by a path
    begins: &'s [(Link, bool)],
    /// [`tree::Tree::heads`]
    heads: std::sync::Arc<tree::Heads>,
    /// [`DepGraph::mentioned_by`]
    mentioned: Vec<String>,
    /// [`tree::Tree::mod_lines`]
    mod_lines: std::sync::Arc<tree::ModLines>,
    /// [`DepGraph::available`]
    available: std::sync::Arc<crate::scope::LoadedModules>,
    /// which module each file is
    homes: std::sync::Arc<Map<FileId, String>>,
    prim_exports: &'s std::sync::Arc<crate::scope::ModuleExports>,
}

/// Where the names of a text lead ([`read_by_names_alone`]).
struct ByNamesAlone {
    /// the modules that a name led into ([`crate::scope::Led::ByName`]), in the order of their names
    led_into: Vec<String>,
    /// [`Scoper::sought`]
    asked_for: Vec<String>,
    /// [`Scoper::paths`], each spelling once
    paths: Vec<crate::scope::PathRead>,
    /// every declaration was read, and nothing in one was refused, as far as it was not `passed_over`
    whole: bool,
    /// [`Scoper::has_passed_over`]
    passed_over: bool,
    /// [`Scoper::unused_leaves`], if `whole`. Else none: behind a refusal names go unread
    unused: Vec<Span>,
    /// The reading stopped before the end of the text, or met a limit in a declaration: the check that elaborates may read more than it has, so
    /// nothing goes by its list. With the limit's refusal, if it was a limit: this reading's frames are deeper than the check's. Or the text has been read too often
    /// ([`readings_do_not_settle`]), with that refusal.
    cut_short: Option<Option<ElabError>>,
    /// [`Scoper::missed`]: if any, the text is to be read again
    missed: Vec<crate::scope::Missed>,
}

/// The modules on the way from a root of the graph to the module that is being visited, in order, and each one's place by
/// its name: so a cycle is seen without a walk of the way at every visit. No name stands on it twice.
#[derive(Default)]
struct Way {
    names: Vec<String>,
    places: crate::hash::TextMap<String, usize>,
}

/// The modules a file reaches through its `import`s, each read once and parsed only when it is elaborated (or the library has a sub-module of it), with the edges
/// between them resolved (or not, with the reason), and a dependencies-first order.
struct DepGraph {
    /// whether the run is under `--allow-holes`: no other goes into a cached file that states holes
    allow_holes: bool,
    /// the name of [`CheckOptions::kernel`]
    kernel: Option<&'static str>,
    /// [`files::added_natives`]
    added_natives: String,
    /// the loading thread's: [`DepGraph::visit`] goes as deep as imports chain
    budget: antt_terms::StackBudget,
    mods: Vec<DepModule>,
    /// the first segments of the modules' names, numbered ([`DepGraph::come_to`])
    heads: std::sync::Arc<crate::elab::reached::Heads>,
    /// how many modules the graph had when they were numbered
    heads_of: usize,
    /// name → node, for every module loaded; in the order of the names, in which the modules under one
    /// name stand together ([`DepGraph::under`])
    index: ByName,
    stated: graph::OfStatedImports,
    /// the `mod` lines read so far ([`tree`])
    tree: tree::Tree,
    /// per module, its table as a module sees it that is neither that one nor below it, once somebody asked
    /// ([`DepGraph::view`])
    outside: std::cell::RefCell<Map<usize, std::sync::Arc<crate::scope::ModuleExports>>>,
    /// of each module that the loop is done with, and that has a table or was left unopened: what the display may ask of it
    /// ([`DepGraph::keep_a_node`])
    nodes: std::sync::Arc<crate::elab::around::Nodes>,
    /// what the libraries pass on, for the display
    passes: std::sync::Arc<crate::passes::Tables>,
    /// the modules that the paths of the file's own `use` lines begin with, as written, the built-in ones too
    /// ([`DepGraph::begun_with`]); empty for an entry whose import lines are given as data
    entry_begins: Vec<(Link, bool)>,
    /// how many of them, from the first, the entry's `use` lines gave. The rest are what the paths of its text lead to ([`DepGraph::go_by_the_entrys_paths`])
    entry_begins_by_lines: usize,
    /// the file's own imports: name, where written, and what they resolved to
    entry_edges: Vec<Edge>,
    /// how many of those, from the first, its `use` lines wrote ([`DepModule::written`])
    entry_written: usize,
    /// [`crate::by_need::Loader::looks_up_late`], where modules are opened late
    looks_up_late: bool,
    /// [`crate::by_need::Loader::sets_wait`], likewise
    sets_wait: bool,
    /// modules that roots outside the graph reach, and that cannot be had: the check is to start over
    lost_beneath: Vec<String>,
    /// the modules that the edges for paths which were dropped led to ([`DepGraph::go_by_the_paths_read`]), or which failed as a cycle. The loop wakes by it what waits for an import, so whoever removes an edge adds its module here
    dropped: Vec<usize>,
    /// mentions that were edges have been settled anew, so what has not had its turn may stand in another order ([`DepGraph::settle_the_mentions`])
    settled_anew: bool,
    /// the mentions that are not yet edges ([`DepGraph::settle_the_mentions`])
    mentions: Vec<Mention<()>>,
    /// the entry file's module, if the graph has an entry ([`DepGraph::add_edges`])
    entry: Option<String>,
    /// whether an import of the entry, directly or through other modules, reached the entry's own
    /// name and was refused there as a cycle. Set only by [`DepGraph::add_imports`], which clears it
    /// first: read it only right after that call
    back_to_entry: bool,
    /// every loaded module once, dependencies before dependents (post-order)
    order: Vec<usize>,
    /// each module's place in `order`
    place: Vec<usize>,
    /// how many modules and how many `dropped` there were when `order` was last what [`DepGraph::put_in_order`] makes of it
    in_order: (usize, usize),
    /// the modules that came with a marker which retires a file ([`DepGraph::take_lower_files_from_below`])
    with_markers: Vec<usize>,
    /// the modules whose files a lower step wrote, and this check over parts could not read
    lost_files: Vec<usize>,
    /// [`elaborate_graph`]'s progress, kept with the graph so that a second call can go on
    /// over the modules that are admitted: per module
    /// its export set once elaborated or loaded (or why it has none), the hashes its importers'
    /// artifacts record for it, and how much of `order` has been admitted
    done: Vec<Option<crate::scope::Loaded>>,
    /// per module, its CONTENT hash ([`crate::artifact::content_hash`]: of what its readers can see of it)
    /// once loaded or written — what the `--@ import` and `--@ saw` lines of the modules that look at it
    /// record and are validated against (named `artifact_hash` from the formats before 12, when it was the
    /// file's digest)
    artifact_hash: Vec<Option<String>>,
    /// the numbers that the checking loop gave the modules' definitions ([`UnfoldRanks`]), once it has begun: each from the turn of its module
    /// on, and 0 until then
    ranks: Option<Vec<u64>>,
    /// whether a module could come as a part ([`crate::carried`], "which check that is"), or the check carries: settled before the first module is visited
    /// ([`DepGraph::lies_over`])
    over_parts: bool,
    /// whether a module whose cached file holds with nothing asked of the session may be left UNOPENED: nobody will ask the
    /// session about it after the loop ([`check_modules`] and its kin, which report and are done)
    leave_unopened: bool,
    /// the module whose checked file the visit does not take ([`Road::Named`])
    named: Option<String>,
    /// [`CheckOptions::session_wanted`] as the caller gave it: an attempt after the first sets the option for itself
    session_wanted: bool,
    /// whether one earlier run has compared the lists of all the parts and hashed files that are in the graph or stand ([`DepGraph::bring_the_lists_together`])
    lists_were_held: bool,
    /// the modules that have had their turns and reach a part
    over_a_part: std::cell::RefCell<Set<usize>>,
    /// whether the run takes files from the modules' second places, and puts its own there ([`Cache::second_place_of`]): it is not under `--allow-holes`, and carries nothing
    has_second_places: bool,
    /// [`GivenUp`]
    passed_over: Vec<(String, crate::artifact::Refused)>,
    /// whether the caller makes the lines of the record of what was judged when the loop is over ([`standing::Front::close`])
    goes_by_the_record: bool,
    /// the directories below that are no step's output
    plain_below: Vec<std::path::PathBuf>,
    /// the roots of the libraries that are not at hand ([`crate::plugin::Plugin::at_hand`])
    not_at_hand: Vec<String>,
    /// what the record says, until the loop is over; and whether modules are opened late, without which none is left unread
    front: Option<(standing::Front, bool)>,
    /// [`standing::Front::rests_as_said`]
    rests_as_said: crate::hash::TextMap<String, String>,
    /// the roots that were to enter late and could not be loaded, each with why
    refused_late: Vec<(String, WhyNot)>,
    /// [`DepGraph::take_what_is_shown`]
    shown_above: Result<std::collections::BTreeMap<usize, crate::carried::Shows>, String>,
    /// each lower module that [`DepGraph::take_what_is_shown`] met, with the modules that are shown through it; under the empty name, those that must be shown
    shown_through: std::collections::BTreeMap<String, Vec<String>>,
    /// the names of the modules that the check was asked for: whole, or as written where a root names nothing
    asked_for: crate::hash::TextSet<String>,
    /// the modules that the loop has come to and left unopened, in the order in which it came to them
    unopened: Vec<usize>,
    /// by module: whether [`DepGraph::to_open_for`] has met it
    met_for_opening: std::cell::RefCell<Vec<bool>>,
    /// shared with whoever opens modules late
    views: crate::by_need::SharedViews,
    /// by unopened module: at most two places that wait for its table (the whole view, the outside view), each with one importer that has that view
    sets_to_come: std::cell::RefCell<Map<usize, Vec<Waits>>>,
    /// for [`DepGraph::supplied`]
    reach_pieces: std::cell::RefCell<crate::scope::ReachPieces>,
    /// per module, once written, left unopened (but see `lists_gone`) or asked for: its content hash, and what it shows its readers under that hash
    /// ([`SoFar::shows`]); `None` if its file's list cannot be read
    #[allow(clippy::type_complexity)]
    shown: std::cell::RefCell<Map<usize, (String, Option<std::sync::Arc<crate::artifact::Shown>>)>>,
    /// [`DepGraph::let_go_of_the_list`]
    lists_gone: std::cell::RefCell<ListsGone>,
    /// the one link to each module that is imported by its whole name ([`DepGraph::link_to`])
    links: crate::hash::TextMap<String, Link>,
    /// by [`standing::Unread::source`], and by the number of a name in that record: the module, once it is in the graph, and the link to it ([`DepGraph::enters_unread`])
    by_number: Vec<Vec<Option<(usize, Link)>>>,
    /// [`crate::artifact::seal_of`] each checked file that this run wrote
    heads_written: std::cell::RefCell<Map<usize, Vec<u8>>>,
    /// Those files' whole heads, for a check that carries: it may share its cache directory with checks that write other files there.
    heads_for_an_interface: std::cell::RefCell<Map<usize, Vec<u8>>>,
    /// for the record of what was judged: the checksum of each file of the cache's own directory that this run wrote or took ([`crate::judged::Line::sum`])
    sums: std::cell::RefCell<Map<usize, String>>,
    /// the modules that stopped as they were read, before anything of them came in, each with the other modules that its check looked at, if all are known
    stopped_by_its_text: Map<usize, Vec<usize>>,
    /// per module, the hashes of its table's two views ([`SoFar::table_hash`]) once admitted and asked for —
    /// what its importers' `--@ import` lines record, each that of the view it went through
    export_hash: Vec<[Option<String>; 2]>,
    /// the modules whose artifact a run over this graph left unused only for its own options' sake,
    /// or for what else the graph holds ([`walks::Turn::for_other_limits`]), and those that it printed and has no file of. Where the
    /// run has no file of one, an importer's artifact is unusable, or cannot be written, for no fault of its own. It is left too, and joins them
    left_for_other_limits: crate::hash::Set<usize>,
    /// The two that follow are the loop's too, as far as it has come. What rests on which holes.
    rests_on_holes: RestsOn,
    /// in a run that allows holes: the modules that have a declaration which stands in by its signature, and those that reach one
    reach_a_hole: crate::hash::Set<usize>,
    /// of those: [`MayRest`]
    may_rest_on_a_hole: std::collections::BTreeMap<usize, MayRest>,
    told: Told,
    /// the way in for what the loop has left out of the kernel, where it loads by need (`crate::by_need`)
    loader: Option<crate::by_need::Loader>,
    admitted_upto: usize,
    /// the place of the module that is visited next, if it has one ([`DepGraph::takes_another_text`])
    again: Option<usize>,
    /// the mentions that would close a cycle, and those that came with them, until nothing else can be done ([`DepGraph::cut_the_cycles`])
    parked: Vec<Mention<usize>>,
    /// the module whose text has just been read, while the mentions that it led to are settled: they are parked if one would close a cycle
    asker: Option<usize>,
    /// [`DepGraph::is_laid_out`]; `None` while it is being laid out
    laid_out_from: Option<usize>,
    order_made_anew: bool,
    /// a mention has led to a module that has not had its turn
    some_waited: bool,
    /// by module: the bytes of its file, from its turn until it is opened ([`DepGraph::keep_whole`])
    kept_whole: std::cell::RefCell<Map<usize, Vec<u8>>>,
    /// what is fetched for the visits, from [`DepGraph::load_roots`] to the end of the loop, in a check on several threads
    for_visits: Option<fetched::ForVisits>,
    /// the threads for that, until the loop takes them
    workers: Option<walks::Employed>,
    /// what is fetched for the turns, while the loop runs
    for_turns: Option<fetched::ForTurns>,
    /// [`CheckOptions::cache_below`]
    below: Lower,
}

/// The places of the graph's modules: hashed for a look-up, which it derefs to, and in the order of the names.
#[derive(Default)]
struct ByName {
    hashed: crate::hash::TextMap<String, usize>,
    sorted: std::collections::BTreeMap<String, usize>,
}

/// What `ANTT_CACHE_DEBUG`'s lines on a whole check go by (docs/packaging.md): counts that nothing else reads. They are the graph's, so that a copy
/// of the process goes on from them.
#[derive(Default)]
struct Told {
    /// the modules that were loaded whole: how many, their kernel items, and the nodes of the term arena that those took
    whole: std::cell::Cell<(usize, usize, usize)>,
    /// how many MB were resident at the last line on the process's growth
    grown_to: std::cell::Cell<usize>,
}

/// Where the time of the thread that chooses goes, for a line under `ANTT_CACHE_DEBUG`. Nothing else goes by it.
struct TimeSpent {
    since: std::time::Instant,
