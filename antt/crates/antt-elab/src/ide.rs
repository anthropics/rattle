// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The surface language as a language-server front end (`antt_ide::FrontEnd`; `docs/tooling.md`,
//! "One server, two front doors"). Coloring and navigation come from what the session knows
//! *before elaboration* — the resolution table and the declared signatures (spec §3.3:
//! "available after phase 4 even when elaboration fails") — so they survive a declaration that
//! does not check; hover shows the declaration's signature, or a binder's annotation, *as
//! written*, and beneath it the elaborated type of the name at that use where elaboration
//! reached it (the type under the current substitution); diagnostics are every rejected
//! declaration's located errors and every hole's goal. A host that embeds antt gets the same analysis
//! under its own resolver, plug-ins and options ([`Surface::with_resolver`], [`Surface::under`]). Not yet: which candidate an overloaded
//! constructor name means (every candidate is offered until then).

mod helper;
mod normal;
mod recovery;
mod refine;
mod shown;
mod solve;
mod split;

pub use helper::Helper;
pub use normal::NormalForm;
pub use shown::{ItemShown, Member, NameShown};
pub use solve::Constraints;
pub(crate) use solve::is_whole;
pub use split::Edit;

use crate::hash::{Map, Set};

use antt_ide::{Analysis, DefSite, Diagnostic, FrontEnd, Hover, Severity, Token, TokenKind};

use crate::ast::GlobalId;
use crate::cst::{self, Cst, Expr, Item};
use crate::elab::{KernelRef, Named, Run};
use crate::scope::{FileId, LeadsTo, LocalKind, ResKind, Resolution, Site};
use crate::session::{self, one_line};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind, Tokens};

/// The surface front end. Claims `.antt` files that are not the core format's (`.core.antt`) —
/// the complement of what `antt_text::ide` claims, so the order the binary asks in does not
/// matter.
pub struct Surface {
    /// the options of every analysis
    options: session::CheckOptions,
    /// [`Surface::with_resolver`]; `None`: project files say
    resolver: Option<Box<ResolverFor>>,
    /// [`Surface::with_enablers`]; `None`: `antt`'s words, or under a resolver those that name no flag and no file
    enablers: Option<session::Enablers>,
    /// [`Surface::keeping_the_session`]
    keeps: bool,
    /// [`Surface::asked_at`]
    at: Option<Span>,
    /// [`Surface::holding`]
    held: Option<std::rc::Rc<session::Held>>,
}

/// Which module the text at a path is, and how it finds its imports, as a host says it ([`Surface::with_resolver`]): the
/// module's dotted name and the resolver for a session that checks it, plug-ins and all
/// ([`crate::plugin::WithPlugins`]). An `Err` says why the text is no module, and then nothing of it is checked. It has the
/// shape of [`session::resolver_for`], which answers from project files. The second argument is the budget of the thread
/// that asks.
pub type ResolverFor = dyn Fn(
    &std::path::Path,
    antt_terms::StackBudget,
) -> Result<(String, Box<session::Resolve<'static>>), String>;

/// Whether `path` names a file in the surface language: what [`Surface`] claims, for a caller that has
/// no front end in hand. It reads the name alone.
pub fn is_surface(path: &str) -> bool {
    path.ends_with(".antt") && !path.ends_with(".core.antt")
}

impl Surface {
    /// The front end for a server or command running on a thread whose stack budget is `stack`
    /// (`antt_terms::with_large_stack` hands it over): a declaration that recurses deeper than
    /// it is reported as rejected (`ResourceLimit`) instead of overflowing the stack.
    pub fn on_stack(stack: antt_terms::StackBudget) -> Surface {
        let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
        let limits = antt_terms::store::Limits::on(stack).with_arena(arena);
        Surface::under(session::CheckOptions::under(limits))
    }

    /// For a host: analyses check a text under the options of the host's own check (cache, limits, form of goals, `allow_holes`). The stack budget must be
    /// that of the thread that analyzes. An analysis records types, takes mounted interfaces as they are, carries nothing, tells no listener, and only
    /// counts the holes of imports.
    pub fn under(options: session::CheckOptions) -> Surface {
        // (every field is named: whoever adds one says whose it is)
        let options = session::CheckOptions {
            record_info: true,
            for_a_report: false,
            interfaces: crate::interface::Taken::Mounted,
            carry: None,
            session_wanted: false,
            shows_goals: |_, _| false,
            lists_tactics: |_| false,
            progress: None,
            places: None,
            computed_types: false,
            normal_form_of: None,
            folds: options.folds,
            implicits_shown: options.implicits_shown,
            no_advice: false,
            heads: options.heads,
            parts_of_the_goal: options.parts_of_the_goal,
            whole_types: options.whole_types,
            types_within: options.types_within,
            limits: options.limits,
            allow_holes: options.allow_holes,
            natives: options.natives,
            kernel: options.kernel,
            axioms: options.axioms,
            cache: options.cache,
            cache_below: options.cache_below,
            passes: options.passes,
            item_encoder: options.item_encoder,
            by_statement: options.by_statement,
            keeps_records: options.keeps_records,
            keeps_files: |_| true,
        };
        Surface {
            options,
            resolver: None,
            enablers: None,
            keeps: false,
            at: None,
            held: None,
        }
    }

    /// This front end checking in `held`'s session, where project files say which module a text is.
    pub fn holding(self, held: std::rc::Rc<session::Held>) -> Surface {
        let held = Some(held);
        Surface { held, ..self }
    }

    /// This front end checking as `antt check --allow-holes` does: a definition with a hole or a refused body mostly stands by its signature, so
    /// what uses it is analyzed too. antt's own commands ask for it.
    pub fn past_holes(mut self) -> Surface {
        self.options.allow_holes = true;
        self
    }

    /// This front end for a host that embeds antt and finds modules in its own way: `resolver` is asked at each analysis,
    /// and at each [`FrontEnd::format`], which module the text is, and no project file is. The path is whatever the host's caller hands to
    /// [`FrontEnd::analyze`], and antt passes it on unread: it need not name a file. The analysis is the one that
    /// `antt tokens`, `antt info` and `antt lsp` answer from (they add [`Surface::past_holes`]), made by the same code, with these differences.
    /// A name declared in a plug-in's module is placed where its plug-in says ([`crate::plugin::Plugin::place`]); where that is nowhere, an
    /// item of a module that the plug-in fills is given by its module and its whole name ([`DefSite::Built`]).
    /// [`Analysis::changed_files`] names the imported modules that are files, and neither a project file nor a plug-in's
    /// module: whether what those rest on still stands is the host's to know. [`FrontEnd::format`] has the
    /// resolver's plug-ins format their own syntax.
    pub fn with_resolver(self, resolver: Box<ResolverFor>) -> Surface {
        Surface {
            resolver: Some(resolver),
            ..self
        }
    }

    /// This front end for a program that reads the types as data (`antt tokens`): a hover's type is printed whole,
    /// within [`crate::report::DATA_CAP`], [`crate::report::DATA_ROOM`] and `limit` bytes a type, if the caller sets
    /// one (`antt tokens --type-limit`), where a person's display stops at its cap.
    pub fn with_whole_types(mut self, limit: Option<usize>) -> Surface {
        let room = crate::report::DATA_ROOM;
        self.options.whole_types = Some(crate::report::WholeTypes { room, limit });
        self
    }

    /// This front end with `antt info --step-limit N`'s limit; `None`: the limit stays.
    pub fn with_step_limit(mut self, max_steps: Option<u64>) -> Surface {
        let limits = self.options.limits;
        self.options.limits = max_steps.map_or(limits, |n| limits.with_max_steps(n));
        self
    }

    /// This front end checking over `cache`, as `antt check` does: a file's imports are loaded from
    /// their checked artifacts where those are still valid, and an
    /// import that is elaborated is cached. The file itself is elaborated, but under [`Surface::types_within`] and in [`Surface::normal_form`].
    pub fn with_cache(mut self, cache: Option<session::Cache>) -> Surface {
        self.options.cache = cache;
        self
    }

    /// This front end with the native extensions that `antt info` or `antt tokens --allow-native-ext EXT,…` names. The
    /// language server names none, and hands over the empty set of its registry: each document's project file says
    /// which extensions are enabled for it ([`session::natives_of`]).
    pub fn with_natives(mut self, natives: antt_terms::native::NativeSet) -> Surface {
        self.options.natives = natives;
        self
    }

    /// This front end with [`session::CheckOptions::kernel`].
    pub fn with_kernel(mut self, kernel: Option<session::kernel::Given>) -> Surface {
        self.options.kernel = kernel;
        self
    }

    /// This front end accepting `axioms` ([`session::CheckOptions::axioms`]). Without this, those that each document's project file names.
    pub fn with_axioms(mut self, axioms: session::AcceptedAxioms) -> Surface {
        self.options.axioms = axioms;
        self
    }

    /// This front end saying in `by`'s words who enabled a native extension, in the note of kind `NativeCode` at the top of a text. For
    /// a host, whose user may have no flag `--allow-native-ext` and no project file to look into. Without this the words are
    /// `antt`'s ([`session::Enablers::of_antt`]), also for a host that hands over no resolver; under a host's resolver
    /// ([`Surface::with_resolver`]) they are words that name no flag and no file ([`session::Enablers::of_a_host`]).
    pub fn with_enablers(self, by: session::Enablers) -> Surface {
        Surface {
            enablers: Some(by),
            ..self
        }
    }

    /// Analyses keep their session, so that [`SurfaceAnalysis::names_shown`] and its neighbors can answer. Such an analysis holds the session's memory until it
    /// is dropped. Use it on the thread that made it.
    pub fn keeping_the_session(self) -> Surface {
        Surface {
            keeps: true,
            ..self
        }
    }

    /// Later analyses record types only for what lies inside `within`, in a declaration, with their computed forms ([`SurfaceAnalysis::computed_type`]). Declarations that it does not touch are read from and
    /// written to the cache's records, as in a check: they have goals and errors, but no parts at holes, and their projections and labels lead nowhere. An empty stretch has none. `None`: all types.
    pub fn types_within(&mut self, within: Option<antt_ide::Span>) {
        self.options.types_within = within.map(|it| Span::new(it.start as usize, it.end as usize));
    }

    /// Later analyses are for a question about this place alone. Unless it lies in a block's header or a line that gives terms, the declarations that it does not touch have no types, and come from the cache's records where they can.
    pub fn asked_at(&mut self, at: Option<antt_ide::Span>) {
        self.at = at.map(|it| Span::new(it.start as usize, it.end as usize));
    }

    /// Whether later answers show implicit arguments ([`session::CheckOptions::implicits_shown`]).
    pub fn show_implicits(&mut self, yes: bool) {
        self.options.implicits_shown = yes;
    }

    /// Checks `text` with `edit` made, as an analysis does. `Err`: what the edit wrote does not parse, or the check could not start or finish.
    fn check(&self, text: (&str, &str), edit: &Edit) -> Result<session::Checked, String> {
        self.check_with(text, &mut vec![edit.clone()], self.options.allow_holes)
    }

    /// As [`Self::check`], and `Err` if the check refuses the edit of the hole with these `goals`, or leaves something open ([`split::left_open`]).
    fn accepted(
        &self,
        text: (&str, &str),
        (edit, goals): (&Edit, &[crate::report::Goal]),
    ) -> Result<session::Checked, String> {
        let checked = self.check(text, edit)?;
        match edit.refused(&checked) {
            Some(refusal) => Err(crate::report::abridged(&refusal.words())),
            None => split::left_open(&edit.written(), goals, &checked).map_or(Ok(checked), Err),
        }
    }

    /// [`Self::check`] with several `edits`, sorted and disjoint. An edit that does not parse in its place is removed; `Err` if none is left.
    fn check_with(
        &self,
        text: (&str, &str),
        edits: &mut Vec<Edit>,
        allow_holes: bool,
    ) -> Result<session::Checked, String> {
        self.check_under(text, edits, |opts| session::CheckOptions {
            allow_holes,
            ..opts
        })
    }

    /// [`Self::check_with`], under the options that `change` makes of [`Self::check`]'s.
    fn check_under(
        &self,
        (path, before): (&str, &str),
        edits: &mut Vec<Edit>,
        change: impl FnOnce(session::CheckOptions) -> session::CheckOptions,
    ) -> Result<session::Checked, String> {
        let (limits, resolver) = (self.options.limits, self.resolver.as_deref());
        let (project, found) = located(path.as_ref(), limits.stack, resolver);
        let (text, mended) = loop {
            let (text, written) = split::with_edits(before, edits);
            let mended = mended(&text, &found, limits.stack);
            let aside = || mended.iter().flat_map(|it| &it.aside).map(|it| it.span);
            let mut parses = (written.iter())
                .map(|new| !aside().any(|it| it.start <= new.end && new.start <= it.end));
            let had = edits.len();
            edits.retain(|_| parses.next() == Some(true));
            if edits.len() == had {
                break (text, mended);
            }
            if edits.is_empty() {
                return Err(WOULD_NOT_PARSE.to_owned());
            }
        };
        let text = mended.as_ref().map_or(&*text, |it| &it.text);
        let checked = antt_terms::store::catch_resource_limit(|| {
            // (a stretch past the end: no types, so every group goes as in a check)
            let types_within = (self.options.types_within).map(|_| Span::at(text.len() + 1));
            let opts = change(session::CheckOptions {
                types_within,
                implicits_shown: false,
                ..self.options.clone()
            });
            match found {
                Ok((module, mut found)) => {
                    let (text, held) = ((path.as_ref(), text), self.held.as_deref());
                    let asked = (opts, false, crate::elab::Gather::Nothing);
                    checked_in(
                        held.zip(project.as_ref()),
                        text,
                        (&module, &mut *found),
                        asked,
                    )
                }
                no_module @ Err(_) => session::try_check_found(text, no_module, opts),
            }
        });
        (checked.map_err(|limit| antt_text::analysis_stopped(&limit, limits.arena_capacity())))?
            .map_err(|refused| refused.to_string())
    }

    /// [`FrontEnd::analyze`] with its own type, which has [`SurfaceAnalysis::goals`].
    pub fn analysis(&self, path: &str, text: &str) -> SurfaceAnalysis {
        analyze_in(
            std::path::Path::new(path),
            text,
            self.options.clone(),
            (self.resolver.as_deref(), self.held.as_deref()),
            (
                self.enablers.as_ref(),
                self.keeps,
                self.at.map(|at| (at, true)),
            ),
        )
    }
}

const NO_HOLE: &str =
    "there's no hole here, or antt stopped at an error in this declaration. Fix that error first";

const WOULD_NOT_PARSE: &str = "antt can't make this edit because the result wouldn't parse";
const IN_A_PROBE: &str = "this hole is inside `{! … !}`. Remove the outer `{!` and `!}` first";
const A_COMMENT: &str = "a comment in this hole would be lost. Move it first";

/// The trimmed text between `{!` and `!}`; empty for any other hole.
fn in_the_hole(text: &str, hole: Span) -> &str {
    let inside = (hole.text(text).strip_prefix("{!")).and_then(|it| it.strip_suffix("!}"));
    inside.unwrap_or_default().trim()
}

/// The one file of an editor analysis.
const FILE: FileId = FileId(0);

impl FrontEnd for Surface {
    fn name(&self) -> &str {
        "surface"
    }
    fn handles(&self, path: &str, text: &str) -> bool {
        let _ = text;
        is_surface(path)
    }
    fn analyze(&self, path: &str, text: &str) -> Box<dyn Analysis> {
        Box::new(self.analysis(path, text))
    }
    fn analyze_near(&self, path: &str, text: &str, at: u32, asked: bool) -> Box<dyn Analysis> {
        // (right behind a word, the word is meant)
        let behind = (text.as_bytes().get(at as usize)).is_none_or(u8::is_ascii_whitespace);
        let at = at.saturating_sub(behind.into());
        let (at, resolver) = (
            Some((Span::at(at as usize), asked)),
            (self.resolver.as_deref(), self.held.as_deref()),
        );
        let how = (self.enablers.as_ref(), self.keeps, at);
        let opts = self.options.clone();
        Box::new(analyze_in(path.as_ref(), text, opts, resolver, how))
    }
    fn format(&self, path: &str, text: &str) -> Result<Option<String>, String> {
        // (a text that is no module is formatted with no plug-in)
        let (natives, stack) = (self.options.natives, self.options.limits.stack);
        let path = std::path::Path::new(path);
        let found = (self.resolver.as_ref()).and_then(|resolver| resolver(path, stack).ok());
        let (plugins, brought) = match found {
            Some((module, mut resolve)) => (
                resolve.plugins(),
                session::operators::brought(&module, text, &mut *resolve, natives, stack),
            ),
            None => (
                Default::default(),
                session::operators::of_file(path, text, natives, stack),
            ),
        };
        let width = crate::fmt::WIDTH;
        match crate::fmt::format_among(text, stack, &plugins, &brought?, width) {
            Ok(formatted) => Ok(Some(formatted)),
            Err(_) if crate::parse_file_with(text, stack, &plugins).is_err() => Ok(None),
            Err(refusal) => Err(refusal.render(text)),
        }
    }
}

/// Everything precomputed from one check of the file, as [`session::try_check_with`] makes it; the answers are plain data, unless the session is kept.
pub struct SurfaceAnalysis {
    tokens: Vec<Token>,
    /// the text whose types were recorded, if not all were
    typed: Option<Span>,
    /// then, all the places that have types
    untyped: Vec<Span>,
    /// [`Analysis::is_long_again`], for an edit and for a question
    long: [bool; 2],
    /// the files of the modules the analyzed file imports, by the file id their sites carry (a
    /// module read from no file has no entry, nor has a plug-in's)
    files: Map<crate::scope::FileId, String>,
    /// for each site in a plug-in's module that an answer may name and that has a place: the file and the place in it, as
    /// the plug-in said ([`crate::plugin::Plugin::place`])
    placed: Map<Site, (String, antt_ide::Span)>,
    /// the name of each module that its plug-in fills with groups, by the file id that its sites carry. No text declares such a
    /// module's items, and several of them may be declared at one site
    built_modules: Map<FileId, String>,
    /// of each item of such a module that an answer may name: its whole name, and what hover shows as declared
    built_items: Map<GlobalId, BuiltItem>,
    /// the name and the text of each enabled native extension's module, by the file id that its sites carry
    native_texts: Map<crate::scope::FileId, (&'static str, &'static str)>,
    /// the resolution table, by occurrence, with the elaborator's rows for the projections `.f` and for the labels of record terms
    refs: Vec<Resolution>,
    /// the occurrences of those projections
    projections: Set<Span>,
    /// the name on each `mod` line, and where its child lies ([`children_of`])
    children: Vec<(Span, Option<DefSite>)>,
    /// the globs of the header that were read, in the text's order
    globs: Vec<GlobSeen>,
    /// [`session::Checked::names_of_the_header`]
    names_of_the_header: Vec<(String, TokenKind)>,
    /// [`Self::computed_type`]
    computed: Vec<(Span, String)>,
    /// each name that the text binds
    bound: Vec<Bound>,
    blocks: Vec<Block>,
    /// what the lines of named blocks bring by name, each behind its block's path
    by_lines: Vec<(String, Resolution)>,
    /// what was put aside since it does not parse
    aside: Vec<Span>,
    /// the clauses, and the cases of each `elim`
    sides: Vec<Sides>,
    kept: Option<Box<shown::Kept>>,
    /// what hovering a name bound at this site shows: a declared name's signature or an
    /// annotated binder's annotation, as written
    shown: Map<Site, String>,
    /// the elaborated type of the name at this occurrence, in its context, where elaboration
    /// reached it
    types: Map<Span, Printed>,
    /// of a name that heads an application: its type at that use
    uses: Map<Span, Printed>,
    /// each `_` that binds something whose type `types` has
    blanks: Set<Span>,
    /// the info tree, flattened (spec §7.3): every elaborated node's type by span, sorted by
    /// (start, end) — the smallest enclosing span answers a hover anywhere
    nodes: Vec<(Span, Printed)>,
    /// [`smallest_nodes`] of `nodes`, made at the first question that needs it
    smallest: Stretches,
    /// matching parentheses of the text (open offset, close offset), outside comments, by either
    /// offset: a parenthesis hovers as the term it encloses (the syntax tree keeps no node for it)
    parens: Map<u32, (u32, u32)>,
    diagnostics: Vec<Diagnostic>,
    /// why the analysis could not begin or could not go on ([`Analysis::refused`])
    refused: Option<String>,
    /// each hole's span with its goals (several when it was elaborated in several branches of a
    /// disjunction and reads differently in each), sorted by (start, end): what hovering the hole shows
    goals: Vec<(Span, Vec<crate::report::Goal>)>,
    /// [`smallest_nodes`] of `goals`, made at the first question
    smallest_goal: Stretches,
    /// the caller's own bound on a type's text, if it set one ([`crate::report::WholeTypes::limit`])
    type_limit: Option<usize>,
    /// the imported modules' sources as read, each with where this file imports it
    /// ([`Analysis::changed_files`])
    read: Vec<(ReadText, Option<antt_ide::Span>)>,
    /// the interface files that antt wrote, each with its sum
    interfaces: Vec<(std::path::PathBuf, String)>,
    /// what the project file said of this file ([`Analysis::changed_files`]); `None`: a host said which module it is, and
    /// no project file was asked ([`Surface::with_resolver`])
    project: Option<Located>,
    /// [`Analysis::caught`]: what the check caught ([`session::Checked::all_caught`]). This is the road on which types are recorded for
    /// the editor, so a panic in the run that records them is heard here
    caught: Vec<antt_ide::Caught>,
}

/// A module's source as an analysis read it.
struct ReadText {
    /// the module's name
    name: String,
    path: std::path::PathBuf,
    /// `artifact::sha256` of the text
    hash: String,
}

impl ReadText {
    /// Whether the file is gone, cannot be read, or holds other text. It always reads the file: size and timestamps can miss a write.
    fn changed(&self) -> bool {
        // (a read of a FIFO would wait for ever)
        let same = |bytes: Vec<u8>| crate::artifact::sha256(&bytes) == self.hash;
        !(self.path.is_file() && std::fs::read(&self.path).is_ok_and(same))
    }
}

/// What the project file says of a file. An analysis of the file takes nothing else from project files.
struct Located {
    /// the analyzed file
    file: std::path::PathBuf,
    /// less the keys that antt does not read, which change no analysis
    said: session::Located,
    /// where the analysis looked for modules' files
    looked: crate::project::Looked,
}

/// [`Located::said`]
pub(crate) fn said_of(file: &std::path::Path) -> session::Located {
    let mut said = crate::project::Project::locate(file);
    if let Ok(Some(project)) = &mut said {
        project.unread.clear();
    }
    said
}

impl Located {
    fn ask(file: &std::path::Path) -> Located {
        let said = said_of(file);
        let (file, looked) = (file.to_path_buf(), crate::project::Looked::noted());
        Located { file, said, looked }
    }

    /// `Some` when the answer is another now: the project file found now, else the one found then.
    /// It asks anew at each call. The answer turns on which project files exist and on more than one of them, so
    /// a hash of one file's bytes would not do.
    fn changed(&self) -> Option<antt_ide::ReadFile> {
        let now = Located::ask(&self.file);
        let path = |l: &Located| Some(l.said.as_ref().ok()?.as_ref()?.file.display().to_string());
        (now.said != self.said).then(|| antt_ide::ReadFile::Project {
            path: path(&now).or_else(|| path(self)),
        })
    }
}

/// An item of a module that its plug-in fills with groups.
struct BuiltItem {
    /// [`DefSite::Built`]'s
    name: String,
    /// `(Module) name : T`, from the item as it was admitted, and the bound that stopped the text, if one did
    /// ([`session::declared_as_admitted`]). `None` for what the kernel holds nothing of: an item that was not admitted, a tactic, a set
    /// of lemmas
    declared: Option<(String, Option<antt_ide::Cut>)>,
}

fn cut_by(by: crate::report::CutBy) -> antt_ide::Cut {
    match by {
        crate::report::CutBy::Display => antt_ide::Cut::Display,
        crate::report::CutBy::Type => antt_ide::Cut::Type,
        crate::report::CutBy::Answer => antt_ide::Cut::Answer,
        crate::report::CutBy::Caller => antt_ide::Cut::Caller,
    }
}

/// A glob of the header that was read: where it stands, the names that it brought and those of the file's leaves that it joined ([`names_brought`]).
struct GlobSeen {
    at: Span,
    /// where the `*` of `from a.b use *` stands
    star: Option<u32>,
    brought: Vec<NameBrought>,
    joined: Vec<NameBrought>,
}

/// A clause, or a case of an `elim`.
struct Sides {
    /// where its left side begins
    left: u32,
    right: Span,
    of: SidesOf,
}

#[derive(Clone, Copy, PartialEq)]
enum SidesOf {
    Clause,
    ClauseWithWhere,
    Case,
}

fn sides(toks: &Tokens, cst: &Cst) -> Vec<Sides> {
    let one = |left, right, of| Sides {
        left: cst.expr_span(toks, left).start,
        right: cst.expr_span(toks, right),
        of,
    };
    let clauses = cst.decls.iter().filter_map(|d| match d {
        cst::Decl::Def { lhs, body, wh, .. } => Some(match wh {
            Some(_) => one(*lhs, *body, SidesOf::ClauseWithWhere),
            None => one(*lhs, *body, SidesOf::Clause),
        }),
        _ => None,
    });
    let items = cst.exprs().iter().flat_map(|e| match e {
        Expr::Seq(items) => &items[..],
        _ => &[],
    });
    let cases = items.flat_map(|it| match it {
        Item::Elim { cases, .. } => &cases.cases[..],
        _ => &[],
    });
    (clauses.chain(cases.map(|it| one(it.lhs, it.body, SidesOf::Case)))).collect()
}

/// A binder of a term.
struct Scope {
    /// where it writes its names
    names: Span,
    /// where they can be used
    over: Span,
    /// it binds an argument in the type of a signature or of a `let`
    of_a_signature: bool,
}

/// The scopes of the text, sorted by where their names begin.
fn scopes(toks: &Tokens, cst: &Cst) -> Vec<Scope> {
    use cst::{Binder, LamBinder as L, Stmt};
    let declared = cst.decls.iter().filter_map(|d| match d {
        cst::Decl::Sig { ty, .. } => Some(*ty),
        _ => None,
    });
    let mut types = Vec::from_iter(declared);
    let mut all = Vec::new();
    // (the names lie from `first` to `last`, and are in scope from after `until` to `end`)
    let mut one = |(first, last), until, end: u32| {
        let names = toks.span(first).join(toks.span(last));
        let start = toks.span(until).end;
        let (over, of_a_signature) = (Span { start, end }, false);
        all.push(Scope {
            names,
            over,
            of_a_signature,
        });
    };
    let end = |e| cst.expr_span(toks, e).end;
    let last = |e| cst.expr_toks(e).1;
    let of_a_lambda = |it: &L| match it {
        L::Name(it) | L::Underscore(it) => ((*it, *it), *it),
        L::Implicit { open, close, .. }
        | L::Tuple { open, close, .. }
        | L::Record {
            kw: open, close, ..
        } => ((*open, *close), *close),
        L::Annotated {
            open, colon, close, ..
        } => ((*open, *colon), *close),
        L::Typed(it) => ((it.open, it.colon), it.close),
    };
    for (e, id) in cst.exprs().iter().zip((0..).map(cst::ExprId)) {
        match e {
            Expr::Lam { binders, .. } => {
                for (names, until) in binders.iter().map(of_a_lambda) {
                    one(names, until, end(id));
                }
            }
            Expr::Let {
                kw, ty, eq, in_kw, ..
            } => {
                types.extend(ty.map(|it| it.1));
                one((*kw, ty.map_or(*eq, |it| it.0)), *in_kw, end(id));
            }
            Expr::Do(block) => {
                for it in &block.items {
                    match it {
                        Stmt::Bind { binder, val, .. } => {
                            one(of_a_lambda(binder).0, last(*val), end(id));
                        }
                        Stmt::Let {
                            kw, ty, eq, val, ..
                        } => {
                            types.extend(ty.map(|it| it.1));
                            one((*kw, ty.map_or(*eq, |it| it.0)), last(*val), end(id));
                        }
                        Stmt::Expr(_) => {}
                    }
                }
            }
            Expr::Pi { binders, .. } => {
                for it in binders {
                    if let Binder::Typed(it) | Binder::Implicit(it) = it {
                        one((it.open, it.colon), it.close, end(id));
                    }
                }
            }
            Expr::Seq(_) | Expr::Arrow { .. } | Expr::Unfold { .. } => {}
        }
        let Expr::Seq(items) = e else { continue };
        for it in items {
            if let Item::Coe { line, .. } | Item::Com { line, .. } = it {
                one((line.name, line.name), line.dot, end(line.body));
            }
            match it {
                Item::SigmaBinder { binder: it, .. } => one((it.open, it.colon), it.close, end(id)),
                Item::RecTy { fields, close, .. } => {
                    for it in fields {
                        one((it.name, it.eq), last(it.val), toks.span(*close).end);
                    }
                }
                Item::Hcom { tubes, .. } | Item::Com { tubes, .. } => {
                    for it in &tubes.tubes {
                        one((it.name, it.name), it.dot, end(it.body));
                    }
                }
                Item::Elim { cases, .. } => {
                    for it in &cases.cases {
                        one(
                            (cst.expr_toks(it.lhs).0, it.mapsto),
                            it.mapsto,
                            end(it.body),
                        );
                    }
                }
                _ => {}
            }
        }
    }
    all.sort_by_key(|it| it.names.start);
    while let Some(ty) = types.pop() {
        match cst.expr(ty) {
            Expr::Pi { binders, cod, .. } => {
                for open in binders.iter().map(|it| toks.span(cst::binder_toks(it).0)) {
                    if let Ok(at) = all.binary_search_by_key(&open.start, |it| it.names.start) {
                        all[at].of_a_signature = true;
                    }
                }
                types.push(*cod);
            }
            Expr::Arrow { cod, .. } => types.push(*cod),
            Expr::Seq(items) if let [Item::Paren { inner, .. }] = items[..] => types.push(inner),
            _ => {}
        }
    }
    all
}

/// Where a named block stands, its path, `X.Y.`, and whether it is `pub`.
type Block = (std::ops::Range<u32>, String, bool);

/// The nearest of `blocks` around the byte `at`.
fn block_at(blocks: &[Block], at: u32) -> Option<&Block> {
    let around = blocks
        .iter()
        .filter(|it| (it.0.start..=it.0.end).contains(&at));
    around.max_by_key(|it| it.0.start)
}

/// A name that the text binds.
struct Bound {
    name: String,
    kind: TokenKind,
    /// where it is written
    at: u32,
    /// where it is offered: a variable in its scope, a `where` function in its whole item, a declaration to the end of the text
    holds: std::ops::Range<u32>,
    /// of a declaration: the named block in which alone it is offered, `X.Y.`
    within: Box<str>,
    is_a_variable: bool,
    /// a level parameter, or an argument in the type of a signature or of a `let`
    of_a_signature: bool,
}

/// A name that a glob brought or joined ([`antt_ide::Brought`]), with what it leads to.
struct NameBrought {
    name: String,
    kind: TokenKind,
    to: Vec<LeadsTo>,
    unfoldable: bool,
}

/// What a glob brought, or joined, name by name, from the rows that the scope checker noted as it read the glob: in the order of the names' bytes, an item before
/// a module of the same name. What one name leads to (constructors may share one) is sorted by `file`, place and item, as a written name's rows in the resolution
/// table are. A name comes unfoldable if each of its rows does.
fn names_brought<K: Ord>(
    rows: &[crate::scope::Brought],
    file: impl Fn(FileId) -> K,
) -> Vec<NameBrought> {
    let place = |r: &crate::scope::Brought| {
        let (module, at) = (r.kind == ResKind::Module, r.site.span);
        (module, file(r.site.file), at.start, at.end, r.item)
    };
    let mut rows: Vec<_> = (rows.iter())
        .map(|r| (crate::names::shown(&r.spelling), r))
        .collect();
    rows.sort_by(|(a, x), (b, y)| a.cmp(b).then_with(|| place(x).cmp(&place(y))));
    rows.dedup();
    rows.chunk_by(|(a, x), (b, y)| a == b && place(x).0 == place(y).0)
        .map(|same| NameBrought {
            name: same[0].0.to_string(),
            kind: token_kind(same[0].1.kind, false),
            to: (same.iter().map(|&(_, r)| (r.site, r.item)))
                .map(|(site, item)| LeadsTo { site, item })
                .collect(),
            unfoldable: same.iter().all(|(_, r)| r.unfold),
        })
        .collect()
}

/// A type as the elaborator printed it.
#[derive(Clone)]
struct Printed {
    text: String,
    /// where the text names something, in its order: the bytes, and what the name leads to
    names: Vec<(antt_ide::Span, LeadsTo)>,
    /// if the printer stopped at a bound, which: `text` is then the beginning alone, without the printer's marker
    cut: Option<antt_ide::Cut>,
}

/// Analyze `text`, the editor's contents of the file at `path`. Its `import`s resolve through the
/// project file governing `path` (docs/packaging.md §2.2; [`session::try_check_path`]): imported
/// modules are read from disk and checked with it, or loaded from `cache` as
/// [`Surface::with_cache`] says. `stack`: the budget of the current thread ([`Surface::on_stack`]; `UNLIMITED` in
/// tests).
pub fn analyze_path(
    path: &std::path::Path,
    text: &str,
    stack: antt_terms::StackBudget,
    cache: Option<session::Cache>,
) -> SurfaceAnalysis {
    let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
    analyze_path_in(
        path,
        text,
        stack,
        cache,
        arena,
        None,
        None,
        Default::default(),
    )
}

/// [`analyze_path`] on a session whose term arena has the capacity `arena` and whose tasks may
/// take `max_steps` steps (`None`: the default); `whole_types` is [`session::CheckOptions::whole_types`]
/// and `natives` [`session::CheckOptions::natives`].
pub(crate) fn analyze_path_in(
    path: &std::path::Path,
    text: &str,
    stack: antt_terms::StackBudget,
    cache: Option<session::Cache>,
    arena: antt_terms::syntax::ArenaCapacity,
    max_steps: Option<u64>,
    whole_types: Option<crate::report::WholeTypes>,
    natives: antt_terms::native::NativeSet,
) -> SurfaceAnalysis {
    let limits = antt_terms::store::Limits::on(stack).with_arena(arena);
    let surface = Surface::under(session::CheckOptions {
        whole_types,
        ..session::CheckOptions::under(limits)
    });
    let surface = (surface.with_cache(cache).with_natives(natives)).with_step_limit(max_steps);
    analyze_in(
        path,
        text,
        surface.options,
        (None, None),
        (None, false, None),
    )
}

/// Which module the text at `path` is, and what the project file said, if it was asked.
fn located(
    path: &std::path::Path,
    stack: antt_terms::StackBudget,
    resolver: Option<&ResolverFor>,
) -> (Option<Located>, session::Found) {
    match resolver {
        Some(resolver) => {
            let found = resolver(path, stack);
            (
                None,
                found.map_err(|why| session::NoModule::by_a_host(path, why)),
            )
        }
        None => {
            let project = Located::ask(path);
            let found = session::resolver_under(
                path,
                project.said.clone(),
                (stack, &crate::interface::Taken::Mounted),
                project.looked.clone(),
            );
            (Some(project), found)
        }
    }
}

/// The check of `text`, in the session that is held if that serves.
fn checked_in(
    held: Option<(&session::Held, &Located)>,
    text: (&std::path::Path, &str),
    (module, found): (&str, &mut session::Resolve<'_>),
    asked: (session::CheckOptions, bool, crate::elab::Gather),
) -> Result<session::Checked, session::SessionRefused> {
    let by = |(held, at): (&session::Held, &Located)| {
        held.check(text, (module, &mut *found), (&at.said, &at.looked), &asked)
    };
    held.and_then(by).unwrap_or_else(|| match asked {
        (opts, keeps, crate::elab::Gather::Nothing) => {
            session::try_check_with(text, module, found, (opts, keeps))
        }
        (opts, keeps, what) => {
            session::try_check_gathering_by_need(text, module, found, (opts, what, keeps))
        }
    })
}

/// [`recovery::mended`], for a text that is a module.
fn mended(
    text: &str,
    found: &session::Found,
    stack: antt_terms::StackBudget,
) -> Option<recovery::Mended> {
    let plugins = found.as_ref().ok()?.1.plugins();
    recovery::mended(text, &|text| {
        crate::parse_file_with(text, stack, &plugins).map(drop)
    })
}

/// Analyses `text` under `opts`, which are a [`Surface`]'s. `resolver`, if one is given, is asked which module the text is, in place of the
/// project file ([`Surface::with_resolver`]); `enablers` and `keeps` are the [`Surface`]'s. `at`: as for [`FrontEnd::analyze_near`].
fn analyze_in(
    path: &std::path::Path,
    text: &str,
    opts: session::CheckOptions,
    (resolver, held): (Option<&ResolverFor>, Option<&session::Held>),
    (enablers, keeps, at): (Option<&session::Enablers>, bool, Option<(Span, bool)>),
) -> SurfaceAnalysis {
    let (stack, arena) = (opts.limits.stack, opts.limits.arena_capacity());
    let (whole_types, natives) = (opts.whole_types, opts.natives);
    let visible = |s: Span| antt_ide::Span::visible(text, s.start as usize, s.end as usize);
    let (project, found) = located(path, stack, resolver);
    let plugins = (found.as_ref()).map_or_else(|_| Default::default(), |(_, r)| r.plugins());
    let mended = mended(text, &found, stack);
    let written = text;
    let (text, unread, aside) = match &mended {
        Some(it) => (&*it.text, &it.errors[..], &it.aside[..]),
        None => (text, &[][..], &[][..]),
    };
    let put_aside = |start: u32, end: u32| {
        let holds = |it: &Span| it.start <= start && end <= it.end;
        aside.iter().map(|it| it.span).find(holds)
    };
    // (the resolver stays here: when the check is over it is asked where the text's child modules lie)
    let mut resolve = None;
    let near = at.filter(|_| found.is_ok()).and_then(|(at, asked)| {
        let (alone, all) = crate::fillings::groups_at(text, at, stack)?;
        Some((alone.or((!asked).then(|| Span::at(text.len() + 1)))?, all))
    });
    let (typed, untyped) = near.unzip();
    // ONE pass through the kernel yields everything: tokens and name resolution from its scoping,
    // signatures as written from its syntax, and every rejected declaration's errors, every hole's
    // goal and the type of each name at its use from its elaboration (the kernel needs its large
    // stack; the server and `antt info` run on it)
    let checked = match antt_terms::store::catch_resource_limit(|| match found {
        Ok((module, found)) => {
            let found = &mut **resolve.insert(found);
            let what = typed.map_or(Default::default(), crate::elab::Gather::Types);
            let held = held.zip(project.as_ref());
            checked_in(held, (path, text), (&module, found), (opts, keeps, what))
        }
        no_module @ Err(_) => session::try_check_found(text, no_module, opts),
    }) {
        Ok(Ok(checked)) => checked,
        Ok(Err(refused)) => {
            let message = match refused {
                session::SessionRefused::Arena(r) => antt_text::not_analyzed(r.arena, &r.why),
                not_apart @ session::SessionRefused::NotApart(_) => not_apart.to_string(),
            };
            return SurfaceAnalysis::only(text, message, project);
        }
        // (the arena can fill outside any declaration's elaboration, while an import's cache file
        // loads, say: that unwinds past the session, and the file's one answer is why)
        Err(limit) => {
            let message = antt_text::analysis_stopped(&limit, arena);
            return SurfaceAnalysis::only(text, message, project);
        }
    };
    #[cfg(test)]
    (session::hooks::AFTER_THE_CHECK.take().into_iter()).for_each(|it| it());
    // (before the check's answer is taken apart: the imported modules' lists, then the file's own)
    let caught = (checked.all_caught().into_iter())
        .map(|(module, c)| antt_ide::Caught {
            module: module.to_string(),
            declaration: crate::names::shown(&c.declaration).into_owned(),
            during: c.during.name().to_string(),
            what: c.what.clone(),
        })
        .collect();
    let not_accepted = crate::report::axioms_not_accepted_in(&checked);
    let session::Checked {
        info,
        decls,
        stopped,
        modules,
        headers,
        module,
        file,
        toks,
        cst,
        mut resolutions,
        globs,
        names_of_the_header,
        signatures,
        comments,
        table,
        globals,
        unused,
        header_warnings,
        ..
    } = checked;
    // (the one thing that is wanted of the session, which is then let go: its arena and tables are large)
    #[expect(
        clippy::disallowed_methods,
        reason = "read once the check is over, for a line that is shown and for places: nothing that is saved goes by it"
    )]
    let in_force = globals.natives();
    let (enabled, native_texts) = (in_force.names(), session::native_texts(in_force));
    #[expect(
        clippy::disallowed_methods,
        reason = "read when the session is over, for the editor's answers, which no cache record keeps"
    )]
    let declared_at: Map<KernelRef, LeadsTo> = (table.rows())
        .map(|(id, g)| {
            let (mut site, item) = (g.site, Some(id));
            if site.file == file {
                site.file = FILE;
            }
            (g.kernel, LeadsTo { site, item })
        })
        .collect();
    // where an item that a printed type names was declared
    let item_named = |of: KernelRef| match of {
        // (a record's field and a sealed constant are definitions to the kernel, and have rows of their own kinds)
        KernelRef::Def(d) => (declared_at.get(&KernelRef::Def(d)))
            .or_else(|| declared_at.get(&KernelRef::Field(d)))
            .or_else(|| declared_at.get(&KernelRef::Sealed(d)))
            .copied(),
        item => declared_at.get(&item).copied(),
    };
    // the items of modules that plug-ins fill, which have no text to be shown from: what is shown of each that an answer may name
    let built_modules: Map<FileId, String> = (modules.iter())
        .filter(|m| m.plugin.as_ref().is_some_and(|s| s.built.is_some()))
        .map(|m| (m.file, m.name.clone()))
        .collect();
    let in_types = (info.iter().flat_map(|i| &i.names)).filter_map(|n| match n.of {
        Named::Item(item) => item_named(item),
        Named::Variable(_) => None,
    });
    let named = resolutions.iter().map(|r| LeadsTo {
        site: r.site,
        item: r.item,
    });
    // (the numbers of files go by the order of the visit, which a held session keeps from an earlier text)
    let names: Map<FileId, &str> = modules.iter().map(|m| (m.file, &*m.name)).collect();
    let by_name = |it: FileId| (it != FILE, !names.contains_key(&it), names.get(&it), it);
    let mut globs: Vec<GlobSeen> = (globs.iter())
        .map(|glob| GlobSeen {
            at: glob.at,
            star: (text[glob.at.end as usize..]
                .trim_start()
                .strip_prefix("use"))
            .map(|it| (text.len() - it.trim_start().len()) as u32)
            .filter(|at| text[*at as usize..].starts_with('*')),
            brought: names_brought(&glob.brought, by_name),
            joined: names_brought(&glob.joined, by_name),
        })
        .collect();
    globs.sort_by_key(|glob| glob.at.start);
    let brought = || {
        (globs
            .iter()
            .flat_map(|glob| glob.brought.iter().chain(&glob.joined)))
        .flat_map(|n| n.to.iter().copied())
    };
    let mut built_items: Map<GlobalId, BuiltItem> = Map::default();
    // (so that a look at a row whose item was not loaded is noted, and is no panic)
    table.begin_a_run();
    for to in named.chain(brought()).chain(in_types) {
        if let (Some(g), Some(module)) = (to.item, built_modules.get(&to.site.file))
            && !built_items.contains_key(&g)
        {
            let module = table.home.mounts.written(module);
            let declared = session::declared_as_admitted(&globals, &table, g, stack, whole_types)
                .map(|(declared, cut)| (format!("({module}) {declared}"), cut.map(cut_by)));
            let name = session::whole_name_of(&globals, &table, g).to_string();
            built_items.insert(g, BuiltItem { name, declared });
        }
    }
    let globals = keeps.then_some(globals);
    // (a kernel rejection can quote a whole hcom system: abridged for the editor; some refusals
    // name flags the editor's commands lack: the note says what helps)
    let worded = |e: &crate::elab::error::ElabError| {
        let flags = crate::message::antt_syntax::the_commands_flags(&e.message);
        antt_text::with_editor_note(crate::report::abridged(&e.words()) + &flags, arena)
    };
    // the places a message names in prose (the report's `related`, docs/elaborator/s7 §7.2), for
    // the editor to list and link: each with words that make sense read alone
    let places = |related: &[crate::elab::error::Related]| -> Vec<antt_ide::RelatedPlace> {
        let mut out: Vec<antt_ide::RelatedPlace> = Vec::new();
        let mut push = |span: Span, message: String| {
            let p = antt_ide::RelatedPlace {
                span: visible(span),
                message,
            };
            if !out.contains(&p) {
                out.push(p);
            }
        };
        for r in related {
            match r {
                crate::elab::error::Related::Introduced { name, describe, at } => {
                    // (a written `_` and a hole are said to be that; an inferred thing is described)
                    let words = match describe.as_str() {
                        "`_`" => format!("`{name}` is this `_`"),
                        "a hole" => format!("`{name}` is this hole"),
                        _ => format!("`{name}` is {describe}, introduced here"),
                    };
                    push(*at, words);
                }
                crate::elab::error::Related::Decided { placeholder, by } => {
                    push(
                        *placeholder,
                        "this `_` was given the value the message shows".to_owned(),
                    );
                    push(
                        *by,
                        "checking this text decided the value of a `_` the message shows"
                            .to_owned(),
                    );
                }
                crate::elab::error::Related::Clause { at } => {
                    push(*at, "a clause the message names".to_owned());
                }
                crate::elab::error::Related::Pattern { at } => {
                    push(*at, "a pattern the message names".to_owned());
                }
                // (no place in the text)
                crate::elab::error::Related::Abstract { .. }
                | crate::elab::error::Related::Guessed { .. }
                | crate::elab::error::Related::Unlike { .. }
                | crate::elab::error::Related::RefusedAt { .. }
                | crate::elab::error::Related::NotInScope { .. }
                | crate::elab::error::Related::Beneath { .. }
                | crate::elab::error::Related::PartLeft(_) => {}
                // (not shown)
                crate::elab::error::Related::PartOfTheGoal(_)
                | crate::elab::error::Related::HeadOf(_) => {}
            }
        }
        out
    };
    // the syntax errors that were mended, then the error that stopped the file, if any (lexical, layout, parse, a scope error outside any
    // group, the built-in prelude failing)
    let unread = Vec::from_iter(unread.iter().cloned().map(Into::into));
    let mut diagnostics: Vec<Diagnostic> = (unread.iter().chain(&stopped))
        .map(|e| Diagnostic {
            span: visible(e.span),
            severity: Severity::Error,
            kind: e.kind.name(),
            message: worded(e),
            related: Vec::new(),
        })
        .collect();
    // What the analysis trusts beside antt: said at the top of the file, as `antt check` says it on its summary line. An
    // editor shows no command line, and the project file, which can enable an extension, is another document.
    if !enabled.is_empty() {
        let by = enablers.cloned().unwrap_or_else(|| match resolver {
            Some(_) => session::Enablers::of_a_host(),
            None => session::Enablers::of_antt(),
        });
        diagnostics.push(Diagnostic {
            span: visible(Span { start: 0, end: 0 }),
            severity: Severity::Information,
            kind: "NativeCode".to_owned(),
            message: format!(
                "native code enabled ({}): what it computes is trusted, not checked",
                session::enabled_by(&enabled, natives, &by)
            ),
            related: Vec::new(),
        });
    }
    // (a file that is no module of a library was not checked: the analysis could not begin, though the text has its colors)
    let no_module = crate::elab::error::ElabErrorKind::NoModule;
    let refused = (stopped.iter().filter(|e| e.kind == no_module))
        .map(worded)
        .next();
    // a module that the imports reach and that is not wholly admitted makes `antt check` reject this
    // file: said at the module's import (a module that stopped is already an error there)
    if let Some(cst) = &cst
        && let Some(toks) = &toks
    {
        use session::Status;
        let of = |m: &session::ModuleReport, s: &[Status]| {
            m.decls.iter().filter(|d| s.contains(&d.status)).count()
        };
        // (holes alone are work in progress, like the file's own goals)
        let kind = |errors: bool| match errors {
            true => ("ImportHasErrors".to_owned(), Severity::Error),
            false => ("ImportHasHoles".to_owned(), Severity::Information),
        };
        let in_error = |m: &session::ModuleReport| {
            of(m, &[Status::Rejected, Status::Unsolved, Status::Skipped]) > 0
        };
        let uses = paths_of(text, toks, cst);
        let mut through: Vec<&session::ModuleReport> = Vec::new();
        // (an axiom is no fault of the module's: what depends on it is usable)
        let unadmitted =
            |m: &session::ModuleReport| m.decls.len() - of(m, &[Status::Admitted, Status::Axiom]);
        for m in (modules.iter()).filter(|m| m.stopped.is_none() && unadmitted(m) > 0) {
            let Some((written, at)) = beginning_with(&uses, m, module.as_deref()) else {
                through.push(m);
                continue;
            };
            let (kind, severity) = kind(in_error(m));
            let (all, standing) = (
                unadmitted(m),
                m.decls.iter().filter(|d| d.stands_in()).count(),
            );
            let so = match standing {
                0 => "can't use what depends on them".to_owned(),
                _ if standing == all => "is analyzed against their signatures".to_owned(),
                _ => format!(
                    "is analyzed against the signatures of {standing} of them, can't use what depends on the others"
                ),
            };
            diagnostics.push(Diagnostic {
                span: visible(at),
                severity,
                kind,
                message: format!("module `{written}` has {all} declaration(s) that were not admitted. This file {so}, and is not accepted yet"),
                related: Vec::new(),
            });
        }
        // the modules that only other modules import have no import here: one entry for them all, at
        // the top of the document, naming the first few
        if !through.is_empty() {
            through.sort_by_key(|m| !in_error(m));
            let mut named: Vec<String> = (through.iter().take(3))
                .map(|m| format!("`{}`", m.name))
                .collect();
            if through.len() > named.len() {
                named.push(format!("{} more", through.len() - named.len()));
            }
            let (kind, severity) = kind(through.iter().any(|m| in_error(m)));
            diagnostics.push(Diagnostic {
                span: antt_ide::Span::visible(text, 0, 0),
                severity,
                kind,
                message: match through.len() {
                    1 => format!("module {}, which this file's imports depend on, has declarations that were not admitted, so this file is not accepted", named[0]),
                    _ => format!("modules that this file's imports depend on have declarations that were not admitted, so this file is not accepted: {}", named.join(", ")),
                },
                related: Vec::new(),
            });
        }
    }
    let mut goal_hovers: Map<Span, Vec<crate::report::Goal>> = Map::default();
    let plain = recovery::without_comments(written);
    let lines = recovery::Lines::of(&plain);
    let item_around = |at: u32| {
        let item = lines.item_around(&plain, at as usize);
        item.start as u32..item.end as u32
    };
    let lacking = Vec::from_iter(aside.iter().map(|it| item_around(it.span.start)));
    let in_what_lacks = |at: Span| lacking.iter().any(|item| item.contains(&at.start));
    // (about a second, for what no record serves; an import that was admitted whole is in the cache from now on)
    let again = |m: &&session::ModuleReport| {
        !matches!(m.checked_file, session::CheckedFile::Held(_))
            && (m.decls.iter()).any(|d| d.status != session::Status::Admitted)
    };
    let again = (decls
        .iter()
        .filter(|d| typed.is_some() || !d.errors.is_empty()))
    .chain(modules.iter().filter(again).flat_map(|m| &m.decls))
    .filter(|d| !d.reused);
    let steps = |d: &session::DeclReport| d.steps.elaboration.saturating_add(d.steps.kernel);
    let micros = |d: &session::DeclReport| d.counters.elab_micros + d.counters.kernel_micros;
    let (many, slow) = again.fold((0, 0), |sum, d| {
        (steps(d).saturating_add(sum.0), sum.1 + micros(d))
    });
    // (a tactic's steps may be slow ones: for a question by the clock too, if that is more than the records save)
    let saved = decls.iter().filter(|d| d.errors.is_empty()).map(steps);
    let saved = saved.fold(0, u64::saturating_add) / 5;
    let long = [false, slow > saved.max(1_000_000)].map(|slow| slow || many > 5_000_000);
    for (k, d) in decls.iter().enumerate() {
        // (where a part of the text was put aside, these errors may come from that alone, and are left out)
        let until = decls.get(k + 1).map_or(u32::MAX, |next| next.span.start);
        let lacks_a_clause =
            (aside.iter()).any(|it| (d.span.start..until).contains(&it.span.start));
        let of_a_lack = |e: &crate::elab::error::ElabError| {
            use crate::elab::error::ElabErrorKind::{MissingCases, Scope};
            let its = e.span.holds_in(text).then(|| e.span.text(text));
            let lost =
                |it: &recovery::Aside| it.declares.is_some() && it.declares.as_deref() == its;
            let follows = |item: &std::ops::Range<u32>| item.end == item_around(e.span.start).start;
            put_aside(e.span.start, e.span.start + 1).is_some()
                || e.kind == MissingCases && lacks_a_clause
                || e.kind == Scope
                    && (in_what_lacks(e.span)
                        || aside.iter().any(lost)
                        || lacks_a_clause && e.span.start == d.span.start
                        || e.span.start == d.span.start && lacking.iter().any(follows))
        };
        // every declaration's errors, a skipped group's scope error included
        // (what was put aside may declare the other names that are missing)
        let scope =
            |e: &&crate::elab::error::ElabError| e.kind == crate::elab::error::ElabErrorKind::Scope;
        let more = d
            .errors
            .iter()
            .skip(1)
            .filter(|e| aside.is_empty() || !scope(e));
        for e in (d.errors.first().into_iter().chain(more)).filter(|e| !of_a_lack(e)) {
            diagnostics.push(Diagnostic {
                span: visible(e.span),
                severity: Severity::Error,
                kind: e.kind.name(),
                message: worded(e),
                related: places(&e.related),
            });
        }
        for note in &d.noted {
            diagnostics.push(Diagnostic {
                span: visible(note.at),
                severity: Severity::Information,
                kind: "Note".to_owned(),
                // (a note can suggest a limit's flag too: a derived member over its limit)
                message: antt_text::with_editor_note(note.words(), arena),
                related: Vec::new(),
            });
        }
        for g in &d.goals {
            // (the reason its normal form is not shown can quote a kernel refusal: noted once,
            // here, for this line and for the hover)
            let mut noted = g.clone();
            noted.normal_note =
                (noted.normal_note.take()).map(|why| antt_text::with_editor_note(why, arena));
            // (a hole that recovery put in: hover shows its goal over the whole stretch, and it has no diagnostic)
            if let Some(whole) = put_aside(g.span.start, g.span.end) {
                noted.span = whole;
                goal_hovers.entry(whole).or_default().push(noted);
                continue;
            }
            let g = &noted;
            // the goal with what is assumed there and the boundary the filler must extend (the
            // binders are the hover's context; the diagnostic is what a reader scans)
            let mut message = String::new();
            if !g.unfolding.is_empty() {
                message.push_str(&format!("unfolding {}\n", g.unfolding.join(" ")));
            }
            if let Some(phi) = &g.cofibration {
                message.push_str(&format!("given {phi}\n"));
            }
            if !g.boundary.is_empty() {
                let faces: Vec<String> = g.boundary.iter().map(crate::report::face_text).collect();
                message.push_str(&format!("boundary {}\n", faces.join(" | ")));
            }
            message.push_str(&format!("⊢ {}", crate::report::goal_type_text_behind(g, 2)));
            message.push_str(&crate::report::line_of_names(g, &message, 2));
            if let Some(p) = &g.probe
                && let Some(e) = &p.error
            {
                message.push_str(&format!(
                    "\nthe term in the hole does not fit: {}",
                    antt_text::with_editor_note(crate::report::abridged(e), arena)
                ));
            }
            // (the blanks that wait for the hole: no obligations, so they have no diagnostic of their own)
            for line in crate::report::blanks_that_wait(g) {
                message.push_str(&format!("\n{line}"));
            }
            diagnostics.push(Diagnostic {
                span: visible(g.span),
                severity: Severity::Information,
                kind: "Goal".to_owned(),
                message,
                // (a filled hole's "does not fit" can name places as an error does)
                related: (g.probe.as_ref())
                    .and_then(|p| p.refusal.as_ref())
                    .map_or_else(Vec::new, |r| places(&r.related)),
            });
            goal_hovers.entry(noted.span).or_default().push(noted);
        }
        // an undetermined implicit, level argument or `_`: where it arose, what decides it
        for o in d.obligations.iter().filter(|o| !in_what_lacks(o.span)) {
            let mut message = format!(
                "{}: {} : {}{}",
                crate::report::not_determined_text(o),
                o.id,
                o.ty.glued,
                crate::report::closed_over_text(o)
            );
            for e in &o.decided_by {
                message.push_str(&format!(
                    "\n{} {}",
                    crate::report::TO_DECIDE_IT,
                    crate::report::edit_text(e)
                ));
            }
            for line in crate::report::tried_lines(o) {
                message.push('\n');
                message.push_str(&line);
            }
            if let Some(n) = &o.note {
                message.push_str(&format!("\nnote: {n}"));
            }
            diagnostics.push(Diagnostic {
                span: visible(o.span),
                severity: Severity::Warning,
                kind: "Unsolved".to_owned(),
                message,
                related: Vec::new(),
            });
        }
    }
    // a leaf of a `use` line that nothing uses
    for leaf in unused.into_iter().filter(|_| aside.is_empty()) {
        diagnostics.push(Diagnostic {
            span: visible(leaf),
            severity: Severity::Warning,
            kind: "UnusedUse".to_owned(),
            message: crate::report::unused_use_text(leaf.text(text)),
            related: Vec::new(),
        });
    }
    // what else the header is warned of, and the text's paths
    for w in &header_warnings {
        diagnostics.push(Diagnostic {
            span: visible(w.at()),
            severity: Severity::Warning,
            kind: w.kind().to_owned(),
            message: crate::report::header_warning_text(w),
            related: Vec::new(),
        });
    }
    // an axiom that the project does not accept
    for (at, message) in not_accepted {
        diagnostics.push(Diagnostic {
            span: visible(at),
            severity: Severity::Error,
            kind: crate::report::AXIOM_NOT_ACCEPTED.to_owned(),
            message,
            related: Vec::new(),
        });
    }
    diagnostics.sort_by_key(|d| (d.span.start, d.span.end));
    // under a cofibration split a use is elaborated once per branch: show every distinct reading
    let mut readings: Map<Span, Vec<Printed>> = Map::default();
    // the readings of a name that heads an application, at its use
    let mut at_their_use: Map<Span, Vec<Printed>> = Map::default();
    // a node recorded more than once (synthesized then checked against the expected type; checked
    // at a subtype's base then at the subtype) keeps its LAST reading in each branch
    let mut node_types: Map<Span, Vec<(Option<Run>, Printed)>> = Map::default();
    // where a tactic's account of its call stands: the type of a call that is the name alone, `cc`, does not replace it
    let mut accounts: Set<Span> = Set::default();
    // the path of each imported module that was read from a file, for DefSite::OtherFile; a built-in
    // module has none, and `def_site` places its names in the compiled-in text; a plug-in's are placed below
    let files: Map<FileId, String> = (modules.iter().filter(|m| m.plugin.is_none()))
        .filter_map(|m| m.path.as_ref().map(|p| (m.file, p.display().to_string())))
        .collect();
    // the rows of the projections `.f` and of the labels of record terms, which the scope checker cannot make: only the elaborator knows the record
    let mut projected: Vec<Resolution> = Vec::new();
    let mut labels: Set<Span> = Set::default();
    let mut computed: Vec<(Span, String)> = Vec::new();
    for i in info {
        // where a name in the printed type is bound or declared; one with no such place is left out
        let site = |of: Named| match of {
            Named::Variable(byte) => rows_at(&resolutions, byte).first().map(|r| {
                LeadsTo::from(Site {
                    file: FILE,
                    span: r.occurrence,
                })
            }),
            Named::Item(item) => item_named(item),
        };
        let names = (i.names.iter())
            .filter_map(|n| {
                let at = antt_ide::Span {
                    start: n.at.start,
                    end: n.at.end,
                };
                Some((at, site(n.of)?))
            })
            .collect::<Vec<_>>();
        if let crate::elab::InfoKind::Projection | crate::elab::InfoKind::Label = i.kind {
            projected.extend(names.first().map(|&(_, to)| Resolution {
                occurrence: i.span,
                site: to.site,
                kind: ResKind::Field,
                item: to.item,
            }));
            if i.kind == crate::elab::InfoKind::Label {
                labels.insert(i.span);
            }
            continue;
        }
        if i.kind == crate::elab::InfoKind::Computed {
            computed.push((i.span, i.ty));
            continue;
        }
        let whole = i.ty.strip_suffix(antt_text::print::CUT_MARKER);
        let printed = Printed {
            cut: i.cut.map(cut_by),
            text: whole.map_or_else(|| i.ty.clone(), str::to_owned),
            names,
        };
        match i.kind {
            kind @ (crate::elab::InfoKind::Name | crate::elab::InfoKind::HeadAtItsUse) => {
                let readings = match kind {
                    crate::elab::InfoKind::Name => &mut readings,
                    _ => &mut at_their_use,
                };
                let readings = readings.entry(i.span).or_default();
                if !(readings.iter()).any(|r| r.text == printed.text && r.cut == printed.cut) {
                    readings.push(printed);
                }
