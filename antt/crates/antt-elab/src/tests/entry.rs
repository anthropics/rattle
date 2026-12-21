// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The session's entry below the parser (src/session/entry.rs), driven here by antt's own scope
//! checker one group at a time, so that what it returns can be held against a file check of the
//! same text.

use super::nm;
use crate::ast::GlobalId;
use crate::names::NameTable;
use crate::scope::{
    Admit, FileId, GlobalEntry, GlobalKind, GlobalTable, ScopeError, Scoped, Scoper, Toks,
};
use crate::session::entry::{Built, Entry, ImportLine, OpenError, PatternVariable};
use crate::session::{CheckOptions, MemoryModules, NoModules, Status, check_with};
use crate::span::Span;
use crate::token::TokIx;
use antt_text::digest::Hashed as _;

const UNLIMITED: antt_terms::StackBudget = antt_terms::StackBudget::UNLIMITED;

/// antt's scope checker as the front end: each group it finishes is submitted to the entry, and
/// the ids the entry minted are what the scope checker declares. The scope checker reads its own
/// copy of the table, brought up to date after each group.
/// One group, by the first name it declares, and how it is spoiled before it is submitted.
type Spoil = Option<(&'static str, fn(&mut Scoped))>;

struct Driver<'n, 's> {
    entry: Entry<'static>,
    names: &'n NameTable<'s, 'static>,
    submitted: Vec<(String, usize)>,
    /// the group of this name is spoiled this way before it is submitted
    spoil: Spoil,
    /// when set, each group is built again through the surface builder, held against what the
    /// scope checker made, and the REBUILT group is what is submitted
    builder: Option<crate::build::Builder<'static>>,
    blocks: super::build::Blocks,
    /// when set, the groups are rebuilt with generated binders in the place of written ones, and not held against what the
    /// scope checker made
    twin: Option<super::build::Twin>,
    rebuilt: usize,
    /// before the group that declares the first name is submitted, the second is begun as the
    /// next module ([`Entry::next_module`])
    modules_at: &'n [(&'n str, &'n str)],
    /// where the refusals stand that the scope checker has told of ([`Admit::unscoped`])
    refused_at: Vec<Span>,
    /// [`Admit::fields_of_the_open`]
    fields_opened: Option<crate::scope::FieldsOpened>,
    /// what has been declared under generated names
    made: Vec<GlobalId>,
}

const GENERATED: &str = ".@generated";

fn less_its_hint(name: &str) -> String {
    let made = name.ends_with(GENERATED);
    (if made { GENERATED } else { name }).to_string()
}

/// A level that a header's line gives to a module, over the levels that the `mod … where` line has `declared`.
fn level_over(
    l: &crate::cst::Level,
    declared: &[String],
    text: &dyn Fn(TokIx) -> String,
) -> Option<antt_terms::level::Level> {
    use crate::cst::Level::{Max, Num, Paren, Plus, Var};
    use antt_terms::level::{Level, LevelParam};
    let over = |l| level_over(l, declared, text);
    match l {
        Num(n) => Some(Level::constant(text(*n).parse().ok()?)),
        Var(x) => (declared.iter().position(|it| *it == text(*x)))
            .map(|k| Level::param(LevelParam(k as u32), 0)),
        Plus(l, _, n) => over(l)?.plus(text(*n).parse().ok()?),
        Max(a, _, b) => Some(over(a)?.max(&over(b)?)),
        Paren { inner, .. } => over(inner),
    }
}

/// The modules to which the dotted names in the terms of `src` and its `use` lines among declarations lead, which a loader fetches too.
fn named_by_paths(
    (src, toks, cst): (&str, &crate::token::Tokens, &crate::cst::Cst),
    module: &str,
    modules: &mut crate::session::Resolve<'_>,
    stack: antt_terms::StackBudget,
) -> Vec<String> {
    let text = |t: TokIx| toks.text(src, t);
    let mut lines = String::from_iter(cst.mods().iter().map(|it| format!("mod {}\n", text(it.0))));
    let leaves = [cst.uses(), cst.uses_in_the_body()].concat();
    let of_a_line = |t: &TokIx| (leaves.iter()).any(|it| it.path == *t || it.groups.contains(t));
    let dotted = (0..toks.toks.len() as u32)
        .map(TokIx)
        .filter(|t| toks.kind(*t) == crate::token::TokKind::QName && !of_a_line(t))
        .filter_map(|t| text(t).rsplit_once('.'))
        // (a bare `*` would be the glob)
        .map(|(path, last)| (path, if last == "*" { "«*»" } else { last }))
        .map(|(path, last)| format!("from {path} use {last}\n"));
    let applied = (cst.uses_in_the_body().into_iter())
        .map(|leaf| format!("use {}\n", text(*leaf.groups.first().unwrap_or(&leaf.path))));
    lines.extend((dotted.chain(applied)).filter(|line| crate::parse_file(line, stack).is_ok()));
    let (toks, cst) = crate::parse_file(&lines, stack).expect("each line parses");
    let named = crate::session::named_by_the_use_lines(&lines, &toks, &cst, module, modules, stack);
    let first = antt_text::show::first_name;
    let found = named.into_iter().filter_map(|line| {
        let whole = line.module.ok().filter(|it| it != module)?;
        let from_a_library = first(&whole) == first(&line.written);
        Some(if from_a_library { line.written } else { whole })
    });
    found.collect()
}

thread_local! {
    /// When set (only by [`replayed_through_the_builder`] under `ANTT_SCOPED_DIGESTS`), a line per
    /// group the scope checker hands over: its first name and two digests of it.
    static GROUP_DIGESTS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

/// What two readings of one group are compared by.
pub(super) struct Tree {
    /// the first name that the group declares
    pub name: String,
    /// the group's tree with no place in it ([`crate::incr::key::GroupKey::tree`]), less the names that `open` lines above it bring
    pub tree: Vec<u8>,
    /// the same tree, less what hangs on who made its names ([`crate::incr::key::GroupKey::likeness`])
    pub likeness: Option<Vec<u8>>,
    /// whether the group is held to its likeness alone: it holds a nested action `(← t)`, say
    pub by_likeness: bool,
    /// whether the scope checker has generated a name in it for the value of an `open` line
    pub opens_a_term: bool,
}

/// One [`Tree`] for each group of a text.
type Trees = Vec<Tree>;

thread_local! {
    /// When set (by [`printed`]): a [`Tree`] for each group that the scope checker hands over.
    static TREES: std::cell::RefCell<Option<Trees>> = const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// The drivers made on this thread rebuild each group with generated binders ([`Driver::twin`]).
    static TWIN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// [`at_tickets`] takes the driven text's IMPORTS from the checked files in this folder, and writes them there
    pub(super) static IMPORTS_FROM: std::cell::RefCell<Option<std::path::PathBuf>> = const { std::cell::RefCell::new(None) };
    /// [`driven`] has each group built again at tickets, so ([`at_tickets`])
    static AT_TICKETS: std::cell::Cell<Option<super::build::AtTickets>> = const { std::cell::Cell::new(None) };
}

thread_local! {
    /// The resolution table of the last text that was driven on this thread while `TREES` was set.
    static RESOLVED: std::cell::RefCell<Vec<crate::scope::Resolution>> = const { std::cell::RefCell::new(Vec::new()) };
    /// What the patterns of that text's groups bind.
    static BOUND: std::cell::RefCell<Vec<PatternVariable>> = const { std::cell::RefCell::new(Vec::new()) };
    /// The print of that text's groups.
    static PRINTED: std::cell::RefCell<crate::print::Printed> = std::cell::RefCell::new(Default::default());
    /// The types that were recorded of them.
    static RECORDED: std::cell::RefCell<Vec<crate::elab::Info>> = const { std::cell::RefCell::new(Vec::new()) };
}

thread_local! {
    /// [`Driver::modules_at`] for the drivers made on this thread (set and reset by [`in_modules`]).
    static MODULES_AT: std::cell::Cell<&'static [(&'static str, &'static str)]> = const { std::cell::Cell::new(&[]) };
}

thread_local! {
    /// The drivers on this thread submit the group that declares this name twice, as a front end
    /// may (antt's own scope checker refuses the second).
    static TWICE: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

thread_local! {
    /// Why each [`Entry::next_module`] a driver on this thread called was refused.
    static MODULES_REFUSED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

thread_local! {
    /// When set: after each group that a driver on this thread submits, the group's first name,
    /// what the entry then lists as installed ([`Entry::elaboration_from_records`]), and what the
    /// submit itself said (`Submitted::installed`).
    static INSTALLED_SO_FAR: std::cell::RefCell<Option<Vec<(String, String, bool)>>> = const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// The time spent inside [`Entry::submit`] on this thread since it was last reset.
    static SUBMIT_TIME: std::cell::Cell<std::time::Duration> = const { std::cell::Cell::new(std::time::Duration::ZERO) };
}

/// Two digests of a group as the scope checker made it: of the group exactly as made (spans, token
/// numbers, arena order, block numbers: ANY difference shows), and of its canonical form
/// (`tests/build.rs` `canon`: arena order aside and unreachable nodes dropped, spans and block
/// numbers kept: what must never move).
fn group_digests(g: &Scoped) -> (String, String) {
    let hex = |s: String| antt_text::hash::Sha256::digest(s.as_bytes()).to_hex();
    (
        hex(format!("{g:?}")),
        hex(format!("{:?}", super::build::canon(g))),
    )
}

impl Driver<'_, '_> {
    /// The table is a copy of the text's tokens. What the scope checker has made since, a name for the value of an `open` or the label of `r.f`, is copied into it, and gets the same
    /// number there. Returns whether one of them is a nested action's.
    fn copies_what_grew(&self, tk: Toks<'_>) -> bool {
        let (own, theirs) = (self.names.toks().tokens(), tk.tokens());
        let holds_an_action = (own.end()..theirs.end())
            .filter_map(|t| theirs.generated(TokIx(t)))
            .any(|(_, g)| crate::scope::nested_action_of(&g.by).is_some());
        own.grow_as(theirs);
        holds_an_action
    }

    /// [`Entry::submit`], timed, its `installed` held to the entry's list and to the group's reports,
    /// no record dropped, and no refusal but of the group that the driver spoils.
    fn submit(
        &mut self,
        built: &Built<'static>,
        first: &str,
    ) -> crate::session::entry::Submitted<'static> {
        use crate::session::RecordUse::{Dropped, Installed};
        let listed = self.entry.elaboration_from_records().len();
        let started = std::time::Instant::now();
        let out = self.entry.submit(self.names, built);
        SUBMIT_TIME.set(SUBMIT_TIME.get() + started.elapsed());
        assert_eq!(
            out.installed,
            self.entry.elaboration_from_records().len() > listed,
            "{first}: the submit and the entry's list disagree on whether it was installed"
        );
        let reported = |d: &crate::session::DeclReport| matches!(d.record, Installed { .. });
        assert!(
            out.reports.is_empty() || out.installed == out.reports.iter().any(reported),
            "{first}: the submit and its reports disagree on whether it was installed"
        );
        let dropped = |d: &crate::session::DeclReport| matches!(d.record, Dropped { .. });
        assert!(
            !out.reports.iter().any(dropped),
            "{first}: a report says that its group's record was dropped"
        );
        assert!(
            out.refused.is_none() || self.spoil.is_some_and(|(which, _)| which == first),
            "{first}: the entry refused a group that antt's own scope checker made: {:?}",
            out.refused
        );
        out
    }
}

impl Admit for Driver<'_, '_> {
    fn admit(
        &mut self,
        tk: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        let holds_an_action = self.copies_what_grew(tk);
        let first = group
            .declared_names()
            .first()
            .map(|t| tk.text(*t).to_string());
        GROUP_DIGESTS.with_borrow_mut(|sink| {
            if let Some(lines) = sink {
                let (made, canon) = group_digests(group);
                lines.push(format!(
                    "{}\t{made}\t{canon}",
                    first.as_deref().unwrap_or("?")
                ));
            }
        });
        TREES.with_borrow_mut(|sink| {
            if let Some(trees) = sink {
                // (A line's definition is named after its first name, which the print may change, so it goes by its number. A host cannot mark such a line `pub`.)
                let name_of = |g: GlobalId| -> std::sync::Arc<str> {
                    match self.made.iter().position(|made| *made == g) {
                        Some(k) => k.to_string().into(),
                        None => globals.get(g).name.as_str().into(),
                    }
                };
                let mut bare = super::print::comparable(group);
                let lists = matches!(&group.kind, crate::scope::ScopedKind::Open { names, .. } if names.is_empty());
                bare.private |= lists;
                let unlimited = antt_terms::StackBudget::UNLIMITED;
                trees.push(Tree {
                    name: less_its_hint(first.as_deref().unwrap_or_default()),
                    tree: crate::incr::key::GroupKey::tree(tk, &name_of, &bare),
                    likeness: crate::incr::key::GroupKey::likeness(tk, &name_of, &bare, unlimited)
                        .map(|(tree, _)| tree),
                    by_likeness: holds_an_action
                        || lists
                        || opens_in_a_where_block(group)
                        || matches!(&group.kind, crate::scope::ScopedKind::Record(r) if r.field_opened.iter().any(Option::is_some)),
                    opens_a_term: (group.members().into_iter())
                        .any(|name| crate::scope::names_an_opened_value(tk.tokens(), name)),
                });
            }
        });
        let mut group = group.clone();
        if let Some((which, how)) = self.spoil
            && first.as_deref() == Some(which)
        {
            how(&mut group);
        }
        let built = match self.builder.as_mut() {
            None => Built::from_scoper(group, self.entry.identity()),
            Some(_) if !super::build::expressible(&group) => {
                Built::from_scoper(group, self.entry.identity())
            }
            Some(b) => {
                let twin = self.twin.as_ref();
                let rebuilt = super::build::rebuild(b, &mut self.blocks, self.names, &group, twin)
                    .unwrap_or_else(|m| {
                        panic!(
                            "{}: the builder refused it: {m}",
                            first.as_deref().unwrap_or("?")
                        )
                    });
                // (a twin's names take their numbers in the scope checker's stream too, so that what it makes next is numbered alike in both)
                tk.tokens().grow_as(self.names.toks().tokens());
                if twin.is_none() && AT_TICKETS.get().is_none() {
                    assert_eq!(
                        super::build::canon(rebuilt.scoped()),
                        super::build::canon(&group),
                        "{}: the builder made another tree",
                        first.as_deref().unwrap_or("?")
                    );
                }
                self.rebuilt += 1;
                rebuilt
            }
        };
        if let Some((_, m)) = (self.modules_at.iter()).find(|(at, _)| Some(*at) == first.as_deref())
            && let Err(why) = self.entry.next_module(m)
        {
            MODULES_REFUSED.with_borrow_mut(|r| r.push(why));
        }
        if TREES.with_borrow(|sink| sink.is_some()) {
            BOUND.with_borrow_mut(|it| it.extend(built.pattern_variables(self.names)));
        }
        let out = self.submit(&built, first.as_deref().unwrap_or("?"));
        INSTALLED_SO_FAR.with_borrow_mut(|sink| {
            if let Some(lines) = sink {
                let so_far = self.entry.elaboration_from_records().join(" ");
                lines.push((first.clone().unwrap_or_default(), so_far, out.installed));
            }
        });
        if TWICE.get().is_some() && TWICE.get() == first.as_deref() {
            self.submit(&built, first.as_deref().unwrap_or("?"));
        }
        self.submitted
            .push((first.unwrap_or_default(), out.reports.len()));
        *globals = self.entry.scope_table().clone();
        self.fields_opened = out.fields_opened;
        self.made.extend(out.generated.iter().map(|it| it.1));
        let generated = out.generated.into_iter().map(|(n, g)| (n.tok(), g));
        Ok((out.minted.into_iter().map(|(n, g)| (n.tok(), g)))
            .chain(generated)
            .collect())
    }

    fn fields_of_the_open(&mut self) -> Option<crate::scope::FieldsOpened> {
        self.fields_opened.take()
    }

    fn fields_ahead(
        &mut self,
        tk: Toks<'_>,
        globals: &mut GlobalTable,
        so_far: &Scoped,
    ) -> Option<crate::scope::FieldsOpened> {
        self.copies_what_grew(tk);
        let fields = self.entry.fields_ahead(self.names, so_far);
        *globals = self.entry.scope_table().clone();
        fields
    }

    /// A group the scope checker (here: the front end) refused goes in through
    /// `submit_refused`.
    fn unscoped(
        &mut self,
        _tk: Toks<'_>,
        globals: &mut GlobalTable,
        _file: FileId,
        _group: Option<TokIx>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        err: &ScopeError,
    ) -> Vec<(TokIx, GlobalId)> {
        use crate::session::entry::{Declared, DeclaredKind};
        let declared: Vec<Declared<'static>> = (names.iter())
            .map(|(t, kind, _)| Declared {
                name: self.names.of_token(*t),
                kind: match kind {
                    GlobalKind::Sort => DeclaredKind::Sort,
                    GlobalKind::Record => DeclaredKind::Record,
                    GlobalKind::Con { .. } => DeclaredKind::Con,
                    _ => DeclaredKind::Def,
                },
                // (the scope checker does not say these through `Admit::unscoped`; no test here looks at
                // what a text with a refused private or operator group exports)
                private: false,
                fixity: None,
            })
            .collect();
        self.refused_at.push(err.span);
        let out = self
            .entry
            .submit_refused(self.names, &declared, err.clone());
        assert!(!out.installed);
        *globals = self.entry.scope_table().clone();
        out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect()
    }
}

/// Submit `src` group by group as module `module` with `imports`, and finish.
fn through_the_entry(
    module: &str,
    src: &str,
    imports: &[ImportLine],
    modules: &mut crate::session::Resolve<'_>,
) -> (crate::session::entry::Finished, Vec<(String, usize)>) {
    through_the_entry_spoiling(module, src, imports, modules, None)
}

/// [`through_the_entry`], one group spoiled on the way.
fn through_the_entry_spoiling(
    module: &str,
    src: &str,
    imports: &[ImportLine],
    modules: &mut crate::session::Resolve<'_>,
    spoil: Spoil,
) -> (crate::session::entry::Finished, Vec<(String, usize)>) {
    let (fin, submitted, _) = through_the_entry_with_exports(module, src, imports, modules, spoil);
    (fin, submitted)
}

/// [`through_the_entry_spoiling`], with what antt's own scope checker would export for the text.
fn through_the_entry_with_exports(
    module: &str,
    src: &str,
    imports: &[ImportLine],
    modules: &mut crate::session::Resolve<'_>,
    spoil: Spoil,
) -> (
    crate::session::entry::Finished,
    Vec<(String, usize)>,
    Vec<crate::scope::Import>,
) {
    let (fin, submitted, exports, _) = driven(
        module,
        src,
        Some(imports),
        modules,
        spoil,
        None,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        None,
    )
    .expect("the text lexes, lays out, parses and scopes as a whole");
    (fin, submitted, exports)
}

/// Submit `src` group by group; `None` if it does not lex, lay out or parse, or if the scope
/// checker stops on the file as a whole. With `imports` left out they are read off the text. With
/// `rebuilt_under`, each group is built again by a builder of the entry that has this stack budget
/// ([`Driver::builder`]).
#[expect(clippy::type_complexity, reason = "a test driver's one return")]
fn driven(
    module: &str,
    src: &str,
    imports: Option<&[ImportLine]>,
    modules: &mut crate::session::Resolve<'_>,
    spoil: Spoil,
    rebuilt_under: Option<antt_terms::StackBudget>,
    opts: CheckOptions,
    records: Option<crate::session::entry::Records<'_>>,
) -> Option<(
    crate::session::entry::Finished,
    Vec<(String, usize)>,
    Vec<crate::scope::Import>,
    usize,
)> {
    let raw = crate::token::lex(src).ok()?;
    let mut toks = crate::layout::layout(src, raw).ok()?;
    // (as a table is that a host made: [`crate::names::NameTable::new`])
    toks.minted = AT_TICKETS.get() == Some(super::build::AtTickets::Ranges);
    let toks = toks;
    let cst = crate::parse::parse(src, &toks, opts.limits.stack).ok()?;
    let read_off: Vec<ImportLine>;
    let imports = match imports {
        Some(i) => i,
        None => {
            let stack = opts.limits.stack;
            let named =
                crate::session::named_by_the_use_lines(src, &toks, &cst, module, modules, stack);
            let mut by_paths = named_by_paths((src, &toks, &cst), module, modules, stack);
            by_paths.retain(|path| !named.iter().any(|line| line.written == *path));
            read_off = (named.into_iter())
                .map(|line| ImportLine {
                    module: line.written,
                    at: line.at,
                })
                .chain(
                    by_paths
                        .iter()
                        .map(|it| ImportLine::new(it, Span::default())),
                )
                // (the prelude is open in every file and is no import line; the built-in
                // `Prim.Axiom` is given one like any other module: `Entry::prelude`)
                .filter(|l| l.module != crate::session::PRIM_MODULE_NAME)
                .collect();
            &read_off
        }
    };
    let entry = match records {
        None => Entry::open(module, imports, modules, opts).ok()?,
        Some(r) => Entry::open_recording(module, imports, modules, opts, r).ok()?,
    };
    let mut names = NameTable::from_toks(Toks::new(src, &toks));
    // (tickets enough for every place of the text, the least last)
    if let Some(how) = AT_TICKETS
        .get()
        .filter(|how| *how != super::build::AtTickets::Ranges)
    {
        let most = 8 * toks.toks.len() as u32 + 8;
        let mut free: Vec<Span> = (0..most)
            .map(|k| names.place(crate::span::Handle(k)))
            .collect();
        free.reverse();
        let one = free.pop().expect("there are eight");
        super::build::TICKETS.set(Some(super::build::Pool {
            how,
            free,
            one,
            given: Default::default(),
            kept: 0,
            in_a_block: false,
            moved: 0,
        }));
    }
    let names = names;
    let available: crate::scope::Available = (entry.imports().iter())
        .map(|(line, found)| (line.module.clone(), found.clone()))
        .chain([(
            crate::session::PRIM_MODULE_NAME.to_string(),
            Ok(std::sync::Arc::new(entry.prelude().clone())),
        )])
        .collect();
    let available = std::sync::Arc::new(available);
    let mut entry = entry;
    // (for a print, the entry is told the text's header as a built module's is told: as data)
    if TREES.with_borrow(|sink| sink.is_some()) {
        entry.prints();
        entry.records();
        use crate::session::entry::{LeafForm, UseLine};
        let text = |t: TokIx| toks.text(src, t).to_string();
        let children: Vec<crate::session::Child> = (cst.mods().into_iter())
            .map(|(name, public)| crate::session::Child {
                name: text(name),
                public,
            })
            .collect();
        // (A line that is given as data holds no glob. So a glob is spelled out here into the leaves that it stands for: one for each spelling among the `pub` rows of
        // the child's table, but those that a `mod` line of the file covers. A glob yields to a declaration and to another leaf of the file too, which this does not model: such a text fails here.)
        let covered = |name: &str| children.iter().any(|c| c.name == name);
        // (nor does it give terms: the print writes such a line for the group that lists them)
        let gives_terms = |line: &&crate::cst::UseDecl| {
            (line.applied.as_ref()).is_some_and(|it| it.levels.is_none())
        };
        let giving = cst.use_lines().filter(gives_terms);
        let giving = Vec::from_iter(giving.flat_map(|line| line.leaves(false, false)));
        let declared = match cst.module_line() {
            Some(crate::cst::Decl::Module {
                levels: Some(levels),
                ..
            }) => Vec::from_iter(levels.names.iter().map(|it| text(*it))),
            _ => Vec::new(),
        };
        let at_levels = |leaf: &crate::cst::UseLeaf| {
            let its = |line: &&crate::cst::UseDecl| {
                (line.leaves(false, false).iter()).any(|it| it.path == leaf.path)
            };
            let line = cst.use_lines().find(its)?;
            let applied = line.applied.as_ref()?;
            let levels = applied.levels.as_ref()?.iter();
            let levels = levels.map(|l| level_over(l, &declared, &text)).collect();
            let names = text(line.tree.span_tokens().0).split('.').count();
            Some(match applied.rest {
                Some(_) => (names, crate::ast::Passes::same()),
                None => (names, crate::ast::Passes::new(levels)),
            })
        };
        let uses: Vec<UseLine> = (cst.uses().iter())
            .filter(|leaf| !giving.iter().any(|it| it.path == leaf.path))
            .flat_map(|leaf| {
                let line = |path: String, unfoldable: bool, form: LeafForm| UseLine {
                    applied: at_levels(leaf),
                    path,
                    rename: leaf.alias.map(|alias| nm(&text(alias))),
                    public: leaf.public,
                    unfoldable,
                    at: toks.span(leaf.path),
                    form: Some(form),
                };
                let whole = leaf.whole(src, &toks);
                let below = whole.strip_suffix(".*").filter(|_| leaf.glob(src, &toks));
                let Some((module, Some(Ok(table)))) = below.map(|m| (m, available.get(m))) else {
                    let form = match leaf.groups.is_empty() {
                        true => LeafForm::Module,
                        false => LeafForm::Item,
                    };
                    return vec![line(whole, leaf.unfoldable, form)];
                };
                let items = (table.names.chunk_by(|a, b| a.spelling == b.spelling))
                    .filter(|same| {
                        same[0].public
                            && !crate::scope::is_made(&same[0])
                            && !covered(&antt_text::atoms::canonical(&same[0].spelling))
                    })
                    .map(|same| {
                        let unfoldable = leaf.unfoldable && same.iter().all(|row| row.unfold);
                        let path = format!("{module}.{}", same[0].spelling);
                        line(path, unfoldable, LeafForm::Item)
                    });
                let modules = (table.modules.iter())
                    .filter(|row| row.public && !covered(row.spelling.characters()))
                    .map(|row| {
                        let path = format!("{module}.{}", row.spelling.characters());
                        line(path, false, LeafForm::Module)
                    });
                items.chain(modules).collect()
            })
            .collect();
        let loaded = std::sync::Arc::new(crate::scope::with_reasons_in_words(&available));
        // (A host may not give a child that is spelled like a definition of the module, as a text may.)
        let declared: Vec<String> = cst.declares().into_iter().map(text).collect();
        let mut children = children;
        children.retain(|child| !declared.contains(&child.name));
        if let Err(refused) = entry.headed(children, &uses, &loaded) {
            eprintln!(
                "{module}: its header is refused as data: {}",
                refused.message
            );
            return None;
        }
    }
    // (where no group is built again, nothing else tells the entry of the `mod … where` line)
    if let (None, Some(crate::cst::Decl::Module { levels, .. })) =
        (rebuilt_under, cst.module_line())
    {
        let levels = levels.iter().flat_map(|it| &it.names);
        let levels = Vec::from_iter(levels.map(|it| names.of_token(*it)));
        let stack = antt_terms::StackBudget::UNLIMITED;
        drop(crate::build::Builder::nth(stack, 0, entry.identity().clone()).module_line(&levels));
    }
    let mut table = entry.scope_table().clone();
    let prelude = std::sync::Arc::new(entry.prelude().clone());
    let builder =
        rebuilt_under.map(|stack| crate::build::Builder::nth(stack, 0, entry.identity().clone()));
    let mut driver = Driver {
        entry,
        names: &names,
        submitted: Vec::new(),
        spoil,
        builder,
        blocks: Default::default(),
        twin: TWIN.get().then(Default::default),
        rebuilt: 0,
        modules_at: MODULES_AT.get(),
        refused_at: Vec::new(),
        fields_opened: None,
        made: Vec::new(),
    };
    let scoped_exports;
    {
        let loaded = available.sorted().map(|(m, _)| m.clone()).collect();
        let mut scoper = Scoper::new(
            src,
            &toks,
            &cst,
            FileId(0),
            &mut table,
            antt_terms::StackBudget::UNLIMITED,
        )
        .with_modules(available)
        // (so that a path goes down from a module that a line brings, as in a file)
        .with_mentioned(loaded)
        .named(module);
        // (the prelude is open in every antt file: session/texts.rs `import_prelude`)
        for i in &prelude.names {
            scoper.import(i.clone());
        }
        scoper.qualify("Prim", std::sync::Arc::clone(&prelude));
        // (a group that does not scope is refused and the file goes on: `Driver::unscoped`)
        scoper.file(&cst.file, &mut driver).ok()?;
        // (What the scope checker refuses outside any group, such as a fixity line that names nothing of its block, it tells no admitter. Of a text the session reports that under no name
        // (`report_loose_scope_errors`): so a front end hands it over like any other refusal of its own.)
        for loose in &scoper.errors {
            if !driver.refused_at.contains(&loose.span) {
                let out = driver.entry.submit_refused(&names, &[], loose.clone());
                assert!(out.refused.is_none(), "{:?}", out.refused);
            }
        }
        scoped_exports = scoper.exports();
        if TREES.with_borrow(|sink| sink.is_some()) {
            RESOLVED.set(scoper.finish());
        }
    }
    if TREES.with_borrow(|sink| sink.is_some()) {
        PRINTED.set(driver.entry.printed());
        RECORDED.set(driver.entry.recorded());
    }
    let rebuilt = driver.rebuilt;
    let taken =
        |records: Vec<&str>, cache: Vec<&str>, clean| (records.join(" "), cache.join(" "), clean);
    let at_the_last = taken(
        driver.entry.elaboration_from_records(),
        driver.entry.elaboration_from_cache(),
        driver.entry.is_clean(),
    );
    let fin = driver.entry.finish(&names);
    assert_eq!(
        at_the_last,
        taken(
            fin.elaboration_from_records(),
            fin.elaboration_from_cache(),
            fin.is_clean()
        ),
        "what the entry says after its last group is what the finished run says"
    );
    Some((fin, driver.submitted, scoped_exports, rebuilt))
}

/// What came of a text that was driven through an entry ([`printed`]).
pub(super) struct Driven {
    pub print: crate::print::Printed,
    pub trees: Trees,
    pub statuses: Vec<(String, Status)>,
    /// each error, with the name of its declaration
    pub errors: Vec<(String, String)>,
    /// the scope checker's resolution table of the text
    pub resolved: Vec<crate::scope::Resolution>,
    /// what the patterns of each group bind, group by group
    pub bound: Vec<PatternVariable>,
    /// the types that were recorded
    pub recorded: Vec<crate::elab::Info>,
    /// whether a note says that some text stands in a dead position, and was passed over
    pub passes_over: bool,
}

/// The declarations' reports of the text `src`, driven through an entry as the module `module`: what a host that builds the module is told. `twin`: as for [`printed`].
pub(super) fn reports_of_the_driven(
    module: &str,
    src: &str,
    modules: &mut crate::session::Resolve<'_>,
    opts: CheckOptions,
    twin: bool,
) -> Option<Vec<crate::session::DeclReport>> {
    TREES.set(Some(Vec::new()));
    TWIN.set(twin);
    let builder = twin.then_some(opts.limits.stack);
    let ran = driven(module, src, None, modules, None, builder, opts, None);
    TWIN.set(false);
    (_, _, _, _, _) = (
        TREES.take(),
        PRINTED.take(),
        RESOLVED.take(),
        BOUND.take(),
        RECORDED.take(),
    );
    let (finished, ..) = ran?;
    Some(finished.report.decls)
}

/// The text `src`, which stands at `path`, driven through an entry; its imports are taken from and left in `cache`, if there is one.
/// `twin`: each group is built again with generated binders in the place of written ones. `None` if it cannot be driven.
pub(super) fn printed(
    path: &std::path::Path,
    src: &str,
    stack: antt_terms::StackBudget,
    cache: Option<&std::path::Path>,
    twin: bool,
) -> Option<Driven> {
    let (module, mut modules) = match crate::session::resolver_for(path, stack) {
        Ok(found) => found,
        Err(_) => (
            "Main".to_string(),
            Box::new(NoModules) as Box<crate::session::Resolve<'static>>,
        ),
    };
    TREES.set(Some(Vec::new()));
    let opts = CheckOptions {
        cache: cache.map(|dir| crate::session::Cache {
            dir: dir.to_path_buf(),
            threads: 0,
        }),
        computed_types: true,
        ..CheckOptions::on(stack)
    };
    TWIN.set(twin);
    let builder = twin.then_some(stack);
    let ran = driven(&module, src, None, &mut *modules, None, builder, opts, None);
    TWIN.set(false);
    let (trees, bound) = (TREES.take().expect("set above"), BOUND.take());
    let (finished, ..) = ran?;
    let statuses = (finished.report.decls.iter()).map(|d| (less_its_hint(&d.name), d.status));
    let errors = (finished.report.decls.iter()).flat_map(|d| {
        d.errors
            .iter()
            .map(|e| (d.name.clone(), e.message.finding()))
    });
    Some(Driven {
        errors: errors.collect(),
        statuses: statuses.collect(),
        print: PRINTED.take(),
        trees,
        resolved: RESOLVED.take(),
        bound,
        recorded: RECORDED.take(),
        passes_over: (finished.report.decls.iter().flat_map(|d| &d.notes))
            .any(|(_, note)| note.contains("that can never hold here")),
    })
}

/// The text `src`, which stands at `path`, driven through an entry with each group built again through the surface builder: where the text has
/// it, or at tickets as `how` says; recording, with the packs `earlier` at hand. `None` if it cannot be driven.
pub(super) fn at_tickets(
    path: &std::path::Path,
    src: &str,
    stack: antt_terms::StackBudget,
    how: Option<super::build::AtTickets>,
    earlier: &[&[u8]],
) -> Option<AtTickets> {
    let (module, mut modules) = match crate::session::resolver_for(path, stack) {
        Ok(found) => found,
        Err(_) => (
            "Main".to_string(),
            Box::new(NoModules) as Box<crate::session::Resolve<'static>>,
        ),
    };
    AT_TICKETS.set(how);
    let opts = CheckOptions {
        cache: IMPORTS_FROM.with_borrow(|dir| {
            dir.clone()
                .map(|dir| crate::session::Cache { dir, threads: 0 })
        }),
        ..CheckOptions::on(stack)
    };
    // (recording, so that each group is keyed and its report held to its extent)
    let records = Some(crate::session::entry::Records { earlier });
    let ran = driven(
        &module,
        src,
        None,
        &mut *modules,
        None,
        Some(stack),
        opts,
        records,
    );
    AT_TICKETS.set(None);
    let pool = super::build::TICKETS.take();
    let (finished, submitted, _, rebuilt) = ran?;
    if let Some(pool) = &pool {
        assert!(
            !pool.free.is_empty(),
            "{}: the tickets ran out",
            path.display()
        );
    }
    // (no check of antt's own broke)
    let modules = std::iter::once(&finished.report).chain(&finished.imported);
    let found = super::internal::in_modules(modules).into_iter();
    super::internal::none(found.map(|f| format!("{}: {f}", path.display())).collect());
    let decls = &finished.report.decls;
    Some(AtTickets {
        statuses: decls.iter().map(|d| (d.name.clone(), d.status)).collect(),
        errors: (decls.iter().flat_map(|d| &d.errors))
            .map(|e| e.message.finding())
            .collect(),
        kernel: kernel_items(&finished),
        said: (decls.iter())
            .map(|d| {
                // (what the incremental oracle's `render` holds of a declaration, with places as they are and not as lines of a text)
                let errors: Vec<_> = (d.errors.iter())
                    .map(|e| (&e.kind, e.span, e.message.finding(), &e.related))
                    .collect();
                let goals: Vec<_> = (d.goals.iter())
                    .map(|g| (g.span, crate::report::goal_text(g)))
                    .collect();
                let owed: Vec<_> = d.obligations.iter().map(crate::report::obligation_text).collect();
                let steps = (d.steps.elaboration, d.steps.kernel, d.steps.generated);
                let metas = (d.counters.metas_created, d.counters.metas_solved);
                format!(
                    "{} {} {:?} {} {steps:?} {metas:?} {} {errors:?} {goals:?} {owed:?} {:?} {:?} {:?} {:?}",
                    d.name,
                    d.kind.name(),
                    d.span,
                    d.signature.name(),
                    d.assumed,
                    d.depends_on_unadmitted,
                    d.depends_on_holes,
                    d.notes,
                    d.auxiliary
                )
            })
            .collect(),
        imported: finished.imported.iter().map(|m| m.name.clone()).collect(),
        module: module.clone(),
        groups: (submitted.len(), rebuilt),
        moved: pool.map_or(0, |pool| pool.moved),
        records: (finished.records.iter())
            .filter(|r| r.module == module)
            .map(|r| (r.made, r.installed))
            .fold((0, 0), |all, r| (all.0 + r.0, all.1 + r.1)),
        packs: (finished.records.iter())
            .filter_map(|r| r.bytes.as_ref().ok().cloned())
            .collect(),
    })
}

/// What came of a text that was driven by [`at_tickets`].
pub(super) struct AtTickets {
    /// each declaration's name and status
    pub statuses: Vec<(String, Status)>,
    /// each error's words
    pub errors: Vec<String>,
    /// the kernel's items, each with its hashes
    pub kernel: Vec<(String, String, String)>,
    /// of each declaration all that its report says but for its status: its name, kind, place, steps, errors, goals, obligations, notes,
    /// auxiliaries, and what it rests on
    pub said: Vec<String>,
    /// the text's own module, and the modules that it reached
    pub module: String,
    pub imported: Vec<String>,
    /// how many groups the text has, and how many of them were built again (the builder cannot say the others)
    pub groups: (usize, usize),
    /// how many places were given as tickets
    pub moved: usize,
    /// of the text's own module: how many records the run made, and how many groups it installed from `earlier`
    pub records: (usize, usize),
    /// the packs that it finished with
    pub packs: Vec<Vec<u8>>,
}

/// The file at `path` driven through the entry as the scope checker makes its groups, and then
/// with every group built again through the surface builder (`tests/build.rs`), with and without
/// records: the reports agree declaration by declaration. How many groups were rebuilt, and
/// whether the file could be driven at all.
pub(super) fn replayed_through_the_builder(
    path: &std::path::Path,
    src: &str,
    stack: antt_terms::StackBudget,
    cache: Option<std::path::PathBuf>,
) -> (usize, bool) {
    let opts = |allow_holes| CheckOptions {
        allow_holes,
        cache: cache
            .clone()
            .map(|dir| crate::session::Cache { dir, threads: 0 }),
        ..CheckOptions::on(stack)
    };
    let run_with = |allow_holes: bool,
                    builder: Option<antt_terms::StackBudget>,
                    records: Option<crate::session::entry::Records<'_>>| {
        let (module, mut modules) = match crate::session::resolver_for(path, stack) {
            Ok(found) => found,
            Err(_) => (
                "Main".to_string(),
                Box::new(NoModules) as Box<crate::session::Resolve<'static>>,
            ),
        };
        let ran = driven(
            &module,
            src,
            None,
            &mut *modules,
            None,
            builder,
            opts(allow_holes),
            records,
        );
        // (every run is asked: what a run caught is compared with nothing below)
        if let Some((finished, ..)) = &ran {
            let modules = std::iter::once(&finished.report).chain(&finished.imported);
            let found = super::internal::in_modules(modules).into_iter();
            super::internal::none(found.map(|f| format!("{}: {f}", path.display())).collect());
        }
        ran
    };
    let run = |builder| run_with(false, builder, None);
    // Under `ANTT_SCOPED_DIGESTS=<file>` the first run also appends a line per group to that file:
    // the module's path, the group's first name and its two digests ([`group_digests`]). It is how a
    // change to the scope checker is held against trunk's own output: run the replay tests with it
    // set, to a file that does not exist yet (lines are appended), on the base and on the change,
    // and compare the two files sorted (the third and fourth fields, both digests, for a change that
    // must move nothing; the fourth alone for one that only reorders the arena or drops unreachable
    // nodes). The path is written relative to antt's root, so two checkouts compare.
    let digest_file = std::env::var_os("ANTT_SCOPED_DIGESTS");
    if digest_file.is_some() {
        GROUP_DIGESTS.set(Some(Vec::new()));
    }
    let first_run = run(None);
    if let (Some(file), Some(lines)) = (&digest_file, GROUP_DIGESTS.take()) {
        use std::io::Write as _;
        let mut out = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(file)
            .expect("the digest file opens");
        // (one write per module, so that lines of two modules never interleave)
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let shown = (root.canonicalize().ok())
            .and_then(|r| {
                path.canonicalize()
                    .ok()?
                    .strip_prefix(r)
                    .ok()
                    .map(|p| p.to_path_buf())
            })
            .unwrap_or_else(|| path.to_path_buf());
        let chunk: String = (lines.iter())
            .map(|l| format!("{}\t{l}\n", shown.display()))
            .collect();
        out.write_all(chunk.as_bytes())
            .expect("the digest file takes a module's lines");
    }
    let Some((plain, _, _, _)) = first_run else {
        eprintln!("could not be driven: {}", path.display());
        return (0, false);
    };
    let rebuilding = || Some(stack);
    let (built, _, _, n) = run(rebuilding()).expect("what drove once drives again");
    let line = |d: &crate::session::DeclReport| {
        (
            d.name.clone(),
            d.status,
            d.steps.elaboration,
            d.steps.kernel,
            d.errors
                .iter()
                .map(|e| e.message.finding())
                .collect::<Vec<_>>(),
            d.notes.iter().map(|n| n.1.clone()).collect::<Vec<_>>(),
        )
    };
    assert_eq!(
        built.report.decls.iter().map(line).collect::<Vec<_>>(),
        plain.report.decls.iter().map(line).collect::<Vec<_>>(),
        "{}",
        path.display()
    );
    // and twice more, rebuilt, keeping records (`Entry::open_recording`), with none and then with the
    // first run's: both report what the plain run does, the second installs every record the first
    // made, holds the same kernel items and leaves the same bytes
    let (cold, _, _, _) = run_with(false, rebuilding(), Some(Default::default()))
        .expect("what drove once drives again");
    let first = packs(&cold);
    // (the scope checker's own groups leave the same bytes)
    let (own, _, _, _) =
        run_with(false, None, Some(Default::default())).expect("what drove once drives again");
    // (but for a group with which it has left a refusal, which is in the key)
    let left = (path.file_stem()).is_some_and(|it| it.to_string_lossy().starts_with("AFormAtA"));
    assert!(
        left || packs(&own) == first,
        "{}: other bytes",
        path.display()
    );
    let (warm, _, _, _) = run_with(
        false,
        rebuilding(),
        Some(crate::session::entry::Records {
            earlier: &slices(&first),
        }),
    )
    .expect("what drove once drives again");
    for (what, fin) in [("recording", &cold), ("from its records", &warm)] {
        assert_eq!(
            fin.report.decls.iter().map(line).collect::<Vec<_>>(),
            plain.report.decls.iter().map(line).collect::<Vec<_>>(),
            "{}, {what}",
            path.display()
        );
        assert_eq!(
            kernel_items(fin),
            kernel_items(&plain),
            "{}, {what}",
            path.display()
        );
        assert_eq!(
            exported(fin),
            exported(&plain),
            "{}, {what}",
            path.display()
        );
    }
    assert_eq!(
        (warm.records[0].installed, warm.records[0].made),
        (cold.records[0].made, 0),
        "{}",
        path.display()
    );
    assert!(packs(&warm) == first, "{}: other bytes", path.display());
    assert!(
        decoded(&first[0]).encode() == first[0],
        "{}: a pack antt wrote is not its own re-encoding",
        path.display()
    );
    // and, for the library's modules, once more recording under `allow_holes`: with no hole in
    // sight the option moves every record's key and nothing else (`CheckOptions::allow_holes`)
    let lib = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/src");
    if path.starts_with(lib) && plain.report.decls.iter().all(|d| d.goals.is_empty()) {
        let at = path.display();
        let granted = |earlier: &[&[u8]]| {
            run_with(true, rebuilding(), Some(Records { earlier }))
                .expect("what drove once drives again")
                .0
        };
        let holes = granted(&[]);
        let lines = |f: &Finished| f.report.decls.iter().map(line).collect::<Vec<_>>();
        assert_eq!(lines(&holes), lines(&plain), "{at}");
        assert_eq!(kernel_items(&holes), kernel_items(&plain), "{at}");
        assert_eq!(exported(&holes), exported(&plain), "{at}");
        let (on, off) = (decoded(&packs(&holes)[0]), decoded(&first[0]));
        assert!(sans_keys(&on) == sans_keys(&off), "{at}: other records");
        let shared = on.records().iter().any(|r| off.peek(&r.key).is_some());
        assert!(!shared, "{at}: a key of one pack is in the other");
        // and from those packs: all is installed unchecked, and nothing else moves
        let theirs = packs(&holes);
        let again = granted(&slices(&theirs));
        assert_eq!(lines(&again), lines(&plain), "{at}");
        assert_eq!(kernel_items(&again), kernel_items(&plain), "{at}");
        assert_eq!(exported(&again), exported(&plain), "{at}");
        assert_eq!(
            (again.records[0].installed, again.records[0].made),
            (holes.records[0].made, 0),
            "{at}"
        );
        assert!(packs(&again) == theirs, "{at}: other bytes");
    }
    (n, true)
}

fn decoded(pack: &[u8]) -> crate::records::Pack {
    crate::records::Pack::decode(pack).expect("a pack").0
}

/// A pack's records, the key of each overwritten.
fn sans_keys(pack: &crate::records::Pack) -> Vec<crate::records::Record> {
    let key = crate::records::RecordKey([0; 32]);
    let mut all: Vec<_> = (pack.records().iter())
        .map(|r| crate::records::Record { key, ..r.clone() })
        .collect();
    all.sort_by_cached_key(|r| format!("{r:?}"));
    all
}

const NAT: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

abbrev two : ℕ
two = add (suc zero) (suc zero)

abbrev bad : ℕ
bad = suc

abbrev uses : ℕ
uses = suc bad
";

/// A module submitted group by group ends in the same declarations, each with the status and the
/// step counts a file check of the same text gives it: the rejected one rejected with the same
/// message, the one that mentions it skipped for depending on it.
#[test]
fn a_module_submitted_group_by_group_is_reported_as_the_file_check_reports_it() {
    let (fin, submitted) = through_the_entry("M", NAT, &[], &mut NoModules);
    let file = check_with(
        NAT,
        "M",
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    );
    let line = |d: &crate::session::DeclReport| {
        (
            d.name.clone(),
            d.status,
            d.steps.elaboration,
            d.steps.kernel,
            d.errors
                .iter()
                .map(|e| e.message.finding())
                .collect::<Vec<_>>(),
            d.depends_on_unadmitted.clone(),
        )
    };
    assert_eq!(
        fin.report.decls.iter().map(line).collect::<Vec<_>>(),
        file.decls.iter().map(line).collect::<Vec<_>>()
    );
    assert_eq!(
        (fin.report.decls.iter().map(|d| (d.name.as_str(), d.status))).collect::<Vec<_>>(),
        [
            ("ℕ", Status::Admitted),
            ("add", Status::Admitted),
            ("two", Status::Admitted),
            ("bad", Status::Rejected),
            ("uses", Status::Skipped),
        ]
    );
    // one submit per group, each returning that group's own reports
    assert_eq!(
        submitted,
        [("ℕ", 1), ("add", 1), ("two", 1), ("bad", 1), ("uses", 1)]
            .map(|(n, k)| (n.to_string(), k))
    );
    assert_eq!(fin.report.name, "M");
    assert!(fin.imported.is_empty());
}

/// What the session caught is handed out for a host's entry too: its own in [`Finished::report`], an imported module's in that
/// module's report, and [`Finished::all_caught`] has both, each with its module's name.
///
/// [`Finished::report`]: crate::session::entry::Finished::report
/// [`Finished::all_caught`]: crate::session::entry::Finished::all_caught
#[test]
fn what_was_caught_is_handed_out_for_an_entry_and_for_what_it_imports() {
    use crate::report::CaughtDuring::ItsOwnRun;
    use crate::session::{Fault, FaultAt, with_planted_fault};
    let nat = (NAT.split("abbrev bad :").next().unwrap())
        .replace("data ℕ :", "pub data ℕ :")
        .replace("add :", "pub add :")
        .replace("two :", "pub two :");
    let src = "from Lib.Nat use ℕ, add, two\n\nabbrev pub four : ℕ\nfour = add two two\n";
    let lines = [ImportLine {
        module: "Lib.Nat".into(),
        at: Span::new(4, 11),
    }];
    let run = |declaration: Option<&str>| {
        let mut lib = MemoryModules([("Lib.Nat".to_string(), nat.clone())].into_iter().collect());
        let mut driven = || through_the_entry("Main", src, &lines, &mut lib).0;
        match declaration {
            None => driven(),
            Some(declaration) => with_planted_fault(
                Fault {
                    declaration: declaration.to_string(),
                    at: FaultAt::Body,
                },
                driven,
            ),
        }
    };
    let seen = |fin: &crate::session::entry::Finished| {
        let all: Vec<(String, String)> = (fin.all_caught().into_iter())
            .map(|(module, c)| {
                assert_eq!(c.during, ItsOwnRun);
                (module.to_string(), c.declaration.clone())
            })
            .collect();
        let imported: usize = fin.imported.iter().map(|m| m.caught.len()).sum();
        (fin.report.caught.len(), imported, all)
    };
    let of = |m: &str, d: &str| vec![(m.to_string(), d.to_string())];
    assert_eq!(seen(&run(None)), (0, 0, Vec::new()));
    assert_eq!(seen(&run(Some("four"))), (1, 0, of("Main", "four")));
    assert_eq!(seen(&run(Some("add"))), (0, 1, of("Lib.Nat", "add")));
}

/// Imports are given as data at `open`: the module they name is loaded and admitted before the
/// first group, its export set handed out by spelling, and an import that names nothing keeps its
/// reason for the front end to report at its own line.
#[test]
fn imports_given_as_data_are_loaded_before_the_first_group() {
    // (what `Main` names of it is marked `pub`)
    let nat = (NAT.split("abbrev bad :").next().unwrap())
        .replace("data ℕ :", "pub data ℕ :")
        .replace("add :", "pub add :")
        .replace("two :", "pub two :");
    let mut lib = MemoryModules([("Lib.Nat".to_string(), nat)].into_iter().collect());
    let src = "from Lib.Nat use ℕ, add, two\n\nabbrev pub four : ℕ\nfour = add two two\n";
    let at = Span::new(4, 11);
    let lines = [
        ImportLine {
            module: "Lib.Nat".into(),
            at,
        },
        ImportLine {
            module: "No.Such".into(),
            at,
        },
        // (a name of the shape of a native extension's module, which no extension ships)
        ImportLine {
            module: "Prim.Native.NoSuch".into(),
            at,
        },
    ];
    let (fin, _) = {
        // (the scope checker reads the import line of `src` itself; the entry was given it as data)
        let only = [lines[0].clone()];
        through_the_entry("Main", src, &only, &mut lib)
    };
    assert_eq!(
        (fin.report.decls.iter().map(|d| (d.name.as_str(), d.status))).collect::<Vec<_>>(),
        [("four", Status::Admitted)]
    );
    assert_eq!(
        fin.imported
            .iter()
            .map(|m| m.name.as_str())
            .collect::<Vec<_>>(),
        ["Lib.Nat"]
    );
    let entry = Entry::open(
        "Main",
        &lines,
        &mut lib,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens");
    let [(_, found), (_, missing), (_, unshipped)] = entry.imports() else {
        panic!("three lines, in the order given")
    };
    let exports = found.as_ref().expect("Lib.Nat loaded");
    assert!(exports.names.iter().any(|i| i.spelling == "two"));
    assert!(missing.is_err(), "{missing:?}");
    // (It was told "internal error: … This is a bug in antt", which it is not.)
    let why = unshipped.as_ref().expect_err("no extension ships it");
    assert!(
        why.starts_with("not found: a `Prim.Native.…` module belongs to a native extension")
            && !why.contains("internal error")
            && !why.contains("bug in antt"),
        "{why}"
    );
    let two = exports
        .names
        .iter()
        .find(|i| i.spelling == "two")
        .unwrap()
        .global;
    assert_eq!(entry.global(two).map(|e| e.name.as_str()), Some("two"));
    assert!(entry.global(GlobalId(u32::MAX)).is_none());
}

/// In a host's entry too a name of the elaborator's says which module declares the item: one that an import line loaded, one that such a module imports in its turn, and the entry's own.
#[test]
fn in_an_entry_a_name_of_the_elaborators_has_the_module_that_declares_the_item() {
    let mut lib = MemoryModules(
        [
            (
                "Lib.Nat",
                "pub mod Deep\npub from Lib.Nat.Deep use 𝔹, true\n\npub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
            ),
            (
                "Lib.Nat.Deep",
                "pub data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n",
            ),
        ]
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .into_iter()
        .collect(),
    );
    let src = "from Lib.Nat use ℕ, zero, 𝔹, true\n\ndata Own : Type 0 where\n  own : Own\n\na : 𝔹\na = zero\n\nb : ℕ\nb = true\n\nc : ℕ\nc = own\n";
    let at = Span::new(4, 11);
    // (one line: `Lib.Nat.Deep` is loaded because `Lib.Nat` imports it)
    let lines = [ImportLine {
        module: "Lib.Nat".into(),
        at,
    }];
    let (fin, _) = through_the_entry("Main", src, &lines, &mut lib);
    let owner = |declaration: &str| -> (String, Option<String>) {
        let d = (fin.report.decls.iter())
            .find(|d| d.name == declaration)
            .expect("declared");
        let Some(crate::matter::Matter::ConstructorOfWrongType(finding)) =
            d.errors[0].message.matter()
        else {
            panic!("{}", d.errors[0].words())
        };
        let crate::matter::constructor_of_wrong_type::Finding::OfAnotherDataType { of, .. } =
            &**finding
        else {
            panic!("{finding:?}")
        };
        let item = &of.0[0];
        (
            item.whole().expect("known").to_string(),
            item.module().map(str::to_string),
        )
    };
    let of = |module: &str, name: &str| (format!("{module}.{name}"), Some(module.to_string()));
    assert_eq!(owner("a"), of("Lib.Nat", "ℕ"));
    assert_eq!(owner("b"), of("Lib.Nat.Deep", "𝔹"));
    assert_eq!(owner("c"), of("Main", "Own"));
}

/// A module that an import of the entry only seems to mention is not among what the entry reports. `Id.App` writes
/// `Id.refl`, the constructor of the prelude's `Id` behind its type's name, which the loader takes for the module `Id.refl`.
#[test]
fn a_module_that_an_import_only_seems_to_mention_is_not_reported() {
    let mut lib = MemoryModules(
        [
            (
                "Id.App",
                "abbrev pub it : (A : Type 0) → (a : A) → Id A a a\nit A a = Id.refl\n",
            ),
            ("Id.refl", "abbrev pub wrong : Type 0\nwrong = Type 0\n"),
        ]
        .into_iter()
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .collect(),
    );
    let src =
        "from Id.App use it\n\nabbrev pub again : (A : Type 0) → (a : A) → Id A a a\nagain = it\n";
    let lines = [ImportLine {
        module: "Id.App".into(),
        at: Span::new(4, 10),
    }];
    let (fin, _) = through_the_entry("Main", src, &lines, &mut lib);
    assert_eq!(
        (fin.report.decls.iter().map(|d| (d.name.as_str(), d.status))).collect::<Vec<_>>(),
        [("again", Status::Admitted)]
    );
    assert_eq!(
        (fin.imported.iter().map(|m| m.name.as_str())).collect::<Vec<_>>(),
        ["Id.App"]
    );
}

/// The first node of `g`'s arena that `pick` takes, rewritten by it.
fn rewrite_first(g: &mut Scoped, pick: &dyn Fn(&crate::ast::Tm) -> Option<crate::ast::Tm>) {
    let n = g.ast.len() as u32;
    for k in 0..n {
        let r = crate::ast::TmRef(k);
        if let Some(new) = pick(g.ast.get(r)) {
            g.ast.replace(r, new);
            return;
        }
    }
    panic!("the group has such a node");
}

/// What the session refuses in a group before it admits it, whoever made the group: each of these
/// spoils one thing in the group of `add` that antt's own scope checker made, and each time `add`
/// is reported rejected with words that say what is wrong, nothing of it reaches the kernel, its
/// name is entered all the same, and `two`, which mentions it, is skipped for depending on it.
#[test]
fn a_group_put_together_wrongly_is_refused_before_it_is_admitted() {
    use crate::ast::{GlobalId, Head, Level, Tm};
    type Case = (&'static str, fn(&mut Scoped), &'static str);
    let cases: [Case; 10] = [
        (
            "an operator whose head is a hole with contents",
            |g| {
                rewrite_first(g, &|t| {
                    matches!(t, Tm::App(..)).then(|| Tm::OpApp {
                        op: Head::Hole {
                            name: None,
                            contents: Some(crate::ast::TmRef(0)),
                        },
                        parts: Vec::new(),
                        args: Vec::new(),
                    })
                })
            },
            "an operator's head is a hole with contents",
        ),
        (
            "a name of an open left unrewritten",
            |g| {
                rewrite_first(g, &|t| {
                    matches!(t, Tm::Head(Head::Sibling(_))).then(|| Tm::Head(Head::Opened { k: 0 }))
                })
            },
            "brought in by an `open`",
        ),
        (
            "a global past the session's rows",
            |g| {
                rewrite_first(g, &|t| {
                    matches!(t, Tm::Head(Head::Global(..)))
                        .then(|| Tm::Head(Head::global(GlobalId(u32::MAX - 7))))
                })
            },
            "the session has only",
        ),
        (
            "something that is no constructor in a constructor's candidate set",
            |g| {
                let sort = (0..g.ast.len() as u32)
                    .find_map(|k| match g.ast.get(crate::ast::TmRef(k)) {
                        Tm::Head(Head::Global(s, _)) => Some(*s),
                        _ => None,
                    })
                    .expect("ℕ is mentioned in add's type");
                rewrite_first(g, &|t| {
                    matches!(t, Tm::Head(Head::Con(_))).then(|| Tm::Head(Head::Con(vec![sort])))
                })
            },
            "is not a constructor",
        ),
        (
            "an empty candidate set",
            |g| {
                rewrite_first(g, &|t| {
                    matches!(t, Tm::Head(Head::Con(_))).then(|| Tm::Head(Head::Con(Vec::new())))
                })
            },
            "candidate set is empty",
        ),
        (
            "a level parameter the group has no name for",
            |g| {
                rewrite_first(g, &|t| {
                    matches!(t, Tm::Head(Head::Global(..))).then(|| Tm::Type(Level::Param(3)))
                })
            },
            "level parameter number 3",
        ),
        (
            "a member of the group that the group does not declare",
            |g| {
                // (the token of `n`, a pattern variable: a name, and not one the group declares)
                let crate::scope::ScopedKind::Function { clauses, .. } = &g.kind else {
                    panic!("add is a function")
                };
                let crate::scope::ClauseLhs::Patterns { pats, .. } = &clauses[0].lhs else {
                    panic!("add's first clause has patterns")
                };
                let Some(crate::ast::ArgPat::Explicit(crate::ast::Pat::Var(n))) =
                    pats.last().cloned()
                else {
                    panic!("its last pattern is the variable n")
                };
                rewrite_first(g, &|t| {
                    matches!(t, Tm::Head(Head::Sibling(_))).then(|| Tm::Head(Head::Sibling(n)))
                })
            },
            "one of this group's own declarations",
        ),
        (
            "a where-function no clause of it declares",
            |g| {
                let crate::scope::ScopedKind::Function { name, .. } = &g.kind else {
                    panic!("add is a function")
                };
                let name = *name;
                rewrite_first(g, &|t| {
                    matches!(t, Tm::Head(Head::Sibling(_))).then(|| Tm::Head(Head::Where(name)))
                })
            },
            "`where`-function",
        ),
        (
            "a variable that no binder in force binds",
            |g| {
                // (byte 3 of the text is inside the word `data`: no binder's name is written there)
                rewrite_first(g, &|t| {
                    matches!(t, Tm::Head(Head::Local(_)))
                        .then(|| Tm::Head(Head::Local(crate::ast::BinderId::at_byte(3))))
                })
            },
            "is not among the binders around that use",
        ),
        (
            "a variable whose binder is written in the group and does not enclose the use",
            |g| {
                // (`add zero n = n`: the first clause's `n`, used in the second clause's body in
                // place of one of that clause's own variables)
                let crate::scope::ScopedKind::Function { clauses, .. } = &g.kind else {
                    panic!("add is a function")
                };
                let Tm::Head(Head::Local(first_n)) = g.ast.get(clauses[0].body).clone() else {
                    panic!("add's first clause's body is the variable n")
                };
                let (mut todo, mut kids) = (vec![clauses[1].body], Vec::new());
                while let Some(t) = todo.pop() {
                    if matches!(g.ast.get(t), Tm::Head(Head::Local(_))) {
                        g.ast.replace(t, Tm::Head(Head::Local(first_n)));
                        return;
                    }
                    kids.clear();
                    g.ast.children(t, &mut kids);
                    todo.extend(kids.iter().copied());
                }
                panic!("add's second clause's body uses a variable");
            },
            "is not among the binders around that use",
        ),
    ];
    for (what, how, words) in cases {
        let (fin, _) =
            through_the_entry_spoiling("M", NAT, &[], &mut NoModules, Some(("add", how)));
        let by_name = |n: &str| {
            (fin.report.decls.iter().find(|d| d.name == n))
                .unwrap_or_else(|| panic!("{what}: {n} is reported"))
        };
        let add = by_name("add");
        assert_eq!(add.status, Status::Rejected, "{what}");
        assert!(
            add.errors
                .iter()
                .any(|e| e.message.finding().contains(words)
                    && e.message.finding().contains("malformed declaration")),
            "{what}: {:?}",
            add.errors
        );
        assert_eq!(
            (add.steps.elaboration, add.steps.kernel),
            (0, 0),
            "{what}: nothing ran"
        );
        let two = by_name("two");
        assert_eq!(two.status, Status::Skipped, "{what}");
        assert_eq!(two.depends_on_unadmitted, ["add"], "{what}");
        assert_eq!(by_name("ℕ").status, Status::Admitted, "{what}");
    }
}

/// The same of a `ruleset`: its list is held as every other group's terms are. A member past the session's rows is
/// refused in words, before the session looks the row up.
#[test]
fn a_set_put_together_wrongly_is_refused_before_its_members_are_read() {
    use crate::ast::{GlobalId, Head, Tm};
    let src = format!("{NAT}\nruleset S = (add, two)\n");
    let spoil: fn(&mut Scoped) = |g| {
        rewrite_first(g, &|t| {
            matches!(t, Tm::Head(Head::Global(..)))
                .then(|| Tm::Head(Head::global(GlobalId(u32::MAX - 7))))
        })
    };
    let (fin, _) = through_the_entry_spoiling("M", &src, &[], &mut NoModules, Some(("S", spoil)));
    let set = (fin.report.decls.iter().find(|d| d.name == "S")).expect("S is reported");
    assert_eq!(set.status, Status::Rejected);
    assert!(
        (set.errors.iter()).any(|e| e.message.finding().contains("the session has only")
            && e.message.finding().contains("malformed declaration")),
        "{:?}",
        set.errors
    );
}

/// A place past the text and a token past the table are refused too, and reported at the start
/// of the text, since the place itself is what is wrong.
#[test]
fn a_place_or_a_token_outside_the_lent_text_is_refused() {
    type Case = (fn(&mut Scoped), &'static str);
    let cases: [Case; 2] = [
        (
            |g| {
                let crate::scope::ScopedKind::Function { clauses, .. } = &mut g.kind else {
                    panic!("add is a function")
                };
                clauses[0].span = Span::new(1 << 30, (1 << 30) + 1);
            },
            "not a piece of the source text",
        ),
        (
            |g| {
                let crate::scope::ScopedKind::Function { name, .. } = &mut g.kind else {
                    panic!("add is a function")
                };
                *name = TokIx(u32::MAX - 1);
            },
            "the name table that came with it has only",
        ),
    ];
    // (nothing after `add` mentions it: a group whose name is no name of the table leaves none
    // behind for a later group to mention)
    let lone = (NAT.split("abbrev two :").next()).expect("the text before `two`");
    for (how, words) in cases {
        let (fin, _) =
            through_the_entry_spoiling("M", lone, &[], &mut NoModules, Some(("add", how)));
        let errors: Vec<String> = (fin.report.decls.iter())
            .flat_map(|d| d.errors.iter().map(|e| e.message.finding()))
            .collect();
        assert!(
            errors.iter().any(|m| m.contains(words)),
            "{words}: {errors:?}"
        );
    }
}

/// A name the session already holds cannot be declared again: the kernel refuses the second
/// declaration at its front door, as it does for a file.
#[test]
fn a_second_declaration_of_a_name_is_refused_by_the_kernel() {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev one : ℕ\none = zero\n";
    let raw = crate::token::lex(src).expect("lexes");
    let toks = crate::layout::layout(src, raw).expect("lays out");
    let cst = crate::parse::parse(src, &toks, antt_terms::StackBudget::UNLIMITED).expect("parses");
    // submit the whole file, then its last group once more
    let (fin, _) = through_the_entry("M", src, &[], &mut NoModules);
    assert_eq!(fin.report.decls.len(), 2);
    struct Again<'n, 's>(Driver<'n, 's>, Option<Scoped>);
    impl Admit for Again<'_, '_> {
        fn admit(
            &mut self,
            tk: Toks<'_>,
            globals: &mut GlobalTable,
            group: &Scoped,
        ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
            self.1 = Some(group.clone());
            self.0.admit(tk, globals, group)
        }
        fn unscoped(
            &mut self,
            tk: Toks<'_>,
            globals: &mut GlobalTable,
            file: FileId,
            group: Option<TokIx>,
            names: &[(TokIx, GlobalKind, Option<Span>)],
            err: &ScopeError,
        ) -> Vec<(TokIx, GlobalId)> {
            self.0.unscoped(tk, globals, file, group, names, err)
        }
    }
    let entry = Entry::open(
        "M",
        &[],
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens");
    let names = NameTable::from_toks(Toks::new(src, &toks));
    let mut table = entry.scope_table().clone();
    let prelude = std::sync::Arc::new(entry.prelude().clone());
    let mut again = Again(
        Driver {
            entry,
            names: &names,
            submitted: Vec::new(),
            spoil: None,
            builder: None,
            blocks: Default::default(),
            twin: None,
            rebuilt: 0,
            modules_at: &[],
            refused_at: Vec::new(),
            fields_opened: None,
            made: Vec::new(),
        },
        None,
    );
    {
        let mut scoper = Scoper::new(
            src,
            &toks,
            &cst,
            FileId(0),
            &mut table,
            antt_terms::StackBudget::UNLIMITED,
        )
        .named("M");
        for i in &prelude.names {
            scoper.import(i.clone());
        }
        scoper.qualify("Prim", std::sync::Arc::clone(&prelude));
        scoper.file(&cst.file, &mut again).expect("scopes");
    }
    let Again(mut driver, last) = again;
    let last = Built::from_scoper(last.expect("the file has groups"), driver.entry.identity());
    let out = driver.entry.submit(&names, &last);
    let [second] = out.reports.as_slice() else {
        panic!(
            "one report for the group submitted again: {:?}",
            out.reports
        )
    };
    assert_eq!(
        (second.name.as_str(), second.status),
        ("one", Status::Rejected)
    );
    assert!(
        second
            .errors
            .iter()
            .any(|e| matches!(e.kind, crate::elab::error::ElabErrorKind::KernelRejected(_))),
        "the kernel is who refuses it: {:?}",
        second.errors
    );
    assert!(out.refused.is_none(), "a rejection, not a malformed group");
}

/// What a finished module exports is what antt's own scope checker exports for the same text:
/// a private name by a row that is not `pub`, which the modules below alone can name, a record's fields
/// left out, constructors that share a spelling separately,
/// each operator with its declared fixity; and the names of a group that did not scope and of a
/// definition the elaborator rejected are exported too, unadmitted, as the scope checker's are.
#[test]
fn a_finished_module_exports_what_the_scope_checker_does() {
    let src = "pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data 𝔹 : Type 0 where
  zero : 𝔹
  one : 𝔹

infixl 6 ◌+◌
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

abbrev hidden : ℕ
hidden = zero

pub record Pt : Type 0 where
  pub px : ℕ
  pub py : ℕ

abbrev pub unscoped : Nope
unscoped = zero

abbrev pub rejected : ℕ
rejected = suc

abbrev mutual
  infixl 7 ◌⊗◌
  pub ◌⊗◌ : ℕ → ℕ → ℕ
  zero ⊗ n = zero
  suc m ⊗ n = n + (m ⊛ n)
  infixl 7 ◌⊛◌
  pub ◌⊛◌ : ℕ → ℕ → ℕ
  m ⊛ n = m ⊗ n
";
    let (fin, _, scoped) = through_the_entry_with_exports("M", src, &[], &mut NoModules, None);
    let statuses: Vec<(&str, Status)> =
        (fin.report.decls.iter().map(|d| (d.name.as_str(), d.status))).collect();
    assert!(
        statuses.contains(&("unscoped", Status::Rejected)),
        "{statuses:?}"
    );
    assert!(
        statuses.contains(&("rejected", Status::Rejected)),
        "{statuses:?}"
    );
    assert_eq!(
        &fin.exports.names[..],
        &scoped[..],
        "the scope checker's own export list"
    );
    let line = |i: &crate::scope::Import| (i.spelling.clone(), i.fixity.map(|f| f.level));
    let (open, kept): (Vec<_>, Vec<_>) = fin.exports.names.iter().partition(|i| i.public);
    assert_eq!(
        kept.into_iter().map(line).collect::<Vec<_>>(),
        [("hidden".to_string(), None)]
    );
    assert_eq!(
        open.into_iter().map(line).collect::<Vec<_>>(),
        [
            ("Pt", None),
            ("one", None),
            ("rejected", None),
            ("suc", None),
            ("unscoped", None),
            ("zero", None),
            ("zero", None),
            ("ℕ", None),
            ("◌+◌", Some(6)),
            ("◌⊗◌", Some(7)),
            ("◌⊛◌", Some(7)),
            ("𝔹", None),
        ]
        .map(|(s, f)| (s.to_string(), f))
    );
    assert_eq!(fin.exports.module, "M");
    assert_eq!(fin.exports.namespaces.len(), 3, "ℕ, 𝔹 and Pt own names");
}

/// A group the front end itself rejected leaves its names behind, unadmitted and exported, and is
/// reported rejected with the front end's own error. (That a later group which mentions one of
/// the names is skipped for depending on it: `a_finished_module_exports_what_the_scope_checker_does`
/// and `a_module_submitted_group_by_group_is_reported_as_the_file_check_reports_it`.)
#[test]
fn a_group_the_front_end_rejected_leaves_its_names_unadmitted() {
    use crate::session::entry::{Declared, DeclaredKind};
    let src = "abbrev broken : Oops\nbroken = nope\n\nabbrev uses : Oops\nuses = broken\n";
    let mut names = NameTable::unbranded(src);
    let at = |what: &str| {
        let s = src.find(what).expect("in the text");
        Span::new(s, s + what.len())
    };
    let broken = names.name(&nm("broken"), at("broken")).expect("a name");
    let mut entry = Entry::open(
        "M",
        &[],
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens");
    let err = ScopeError {
        span: at("Oops"),
        message: "`Oops` is not in scope".into(),
        kind: Default::default(),
    };
    let out = entry.submit_refused(
        &names,
        &[Declared {
            name: broken,
            kind: DeclaredKind::Def,
            private: false,
            fixity: None,
        }],
        err,
    );
    let [(n, id)] = out.minted.as_slice() else {
        panic!("one name entered: {:?}", out.minted)
    };
    assert_eq!(
        (*n, entry.global(*id).map(|e| e.name.as_str())),
        (broken, Some("broken"))
    );
    let [rep] = out.reports.as_slice() else {
        panic!("one report: {:?}", out.reports)
    };
    assert_eq!(
        (rep.name.as_str(), rep.status),
        ("broken", Status::Rejected)
    );
    assert!(
        rep.errors
            .iter()
            .any(|e| e.message.finding().contains("`Oops` is not in scope"))
    );
    // (it is declared all the same, and exported: an importer that mentions it is told that it
    // depends on an unadmitted declaration, as for a group antt's own scope checker refused)
    assert_eq!(
        (entry.exports().names.iter())
            .map(|i| i.spelling.as_str())
            .collect::<Vec<_>>(),
        ["broken"]
    );
}

/// The recording session mints a row per declared name in order and keeps what it was given, with
/// no kernel behind it: what a front end's lowering is tested against.
#[test]
fn the_recording_session_mints_ids_in_order_and_elaborates_nothing() {
    use crate::session::entry::Session;
    use crate::session::entry::testing::RecordingSession;
    let raw = crate::token::lex(NAT).expect("lexes");
    let toks = crate::layout::layout(NAT, raw).expect("lays out");
    let cst = crate::parse::parse(NAT, &toks, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let names = NameTable::from_toks(Toks::new(NAT, &toks));
    struct Through<'n, 's>(RecordingSession<'static>, &'n NameTable<'s, 'static>);
    impl Admit for Through<'_, '_> {
        fn admit(
            &mut self,
            tk: Toks<'_>,
            globals: &mut GlobalTable,
            group: &Scoped,
        ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
            self.1.toks().tokens().grow_as(tk.tokens());
            let built = Built::from_scoper(group.clone(), self.0.identity());
            let out = self.0.submit(self.1, &built);
            assert!(!out.installed);
            // (the scope checker's table: the same rows the recording session made)
            for (n, g) in &out.minted {
                let e = self.0.global(*g).expect("minted").clone();
                assert_eq!(globals.push(e), *g, "{}", self.1.text(*n));
            }
            Ok(out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect())
        }
        fn unscoped(
            &mut self,
            _tk: Toks<'_>,
            _globals: &mut GlobalTable,
            _file: FileId,
            _group: Option<TokIx>,
            _names: &[(TokIx, GlobalKind, Option<Span>)],
            err: &ScopeError,
        ) -> Vec<(TokIx, GlobalId)> {
            panic!("the test's text scopes: {err:?}")
        }
    }
    let mut table = GlobalTable::default();
    let mut through = Through(
        RecordingSession::on_stack(antt_terms::StackBudget::UNLIMITED),
        &names,
    );
    Scoper::new(
        NAT,
        &toks,
        &cst,
        FileId(0),
        &mut table,
        antt_terms::StackBudget::UNLIMITED,
    )
    .file(&cst.file, &mut through)
    .expect("scopes");
    let first_names: Vec<String> = (through.0.submitted.iter())
        .map(|b| {
            names
                .toks()
                .text(b.scoped().declared_names()[0])
                .to_string()
        })
        .collect();
    assert_eq!(first_names, ["ℕ", "add", "two", "bad", "uses"]);
    assert_eq!(
        through.0.global(GlobalId(0)).map(|e| e.name.as_str()),
        Some("ℕ")
    );
    assert_eq!(
        through
            .0
            .global(GlobalId(2))
            .map(|e| (e.name.as_str(), e.kind)),
        Some(("suc", GlobalKind::Con { sort: GlobalId(0) }))
    );
}

/// A FILE check goes through the same checks, and a group they refuse costs that file one
/// declaration, not the rest of it: the group is reported rejected in the words for antt's own
/// bug, nothing of it runs, its name is entered, what mentions it is skipped, and what follows is
/// checked.
#[test]
fn a_file_check_refuses_a_malformed_group_of_its_own_and_goes_on() {
    use crate::session::{Fault, FaultAt, check_with_fault};
    let c = check_with_fault(
        NAT,
        "M",
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        Fault {
            declaration: "add".into(),
            at: FaultAt::SpoiledGroup,
        },
    );
    assert!(c.stopped.is_none(), "the file goes on: {:?}", c.stopped);
    let by_name = |n: &str| {
        (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("{n} is reported"))
    };
    let add = by_name("add");
    assert_eq!(add.status, Status::Rejected);
    assert!(
        add.errors.iter().any(|e| e
            .message
            .finding()
            .contains("internal error: antt's scope checker produced a malformed declaration")
            && e.message.finding().contains("Please report it")
            // (a gate that goes by the kind hears it)
            && e.kind == crate::elab::error::ElabErrorKind::Internal),
        "{:?}",
        add.errors
    );
    assert_eq!((add.steps.elaboration, add.steps.kernel), (0, 0));
    assert_eq!(by_name("two").status, Status::Skipped);
    assert_eq!(by_name("two").depends_on_unadmitted, ["add"]);
    assert_eq!(by_name("ℕ").status, Status::Admitted);
    assert_eq!(
        by_name("bad").status,
        Status::Rejected,
        "what follows is still checked"
    );
}

/// A group whose key's walk ran out of stack is admitted all the same, and leaves no record. The groups
/// round it are recorded as ever.
#[test]
fn a_group_without_a_key_for_its_depth_is_admitted_and_leaves_no_records() {
    use crate::session::{Cache, Fault, FaultAt, check_with_fault};
    let src = "data N : Type 0 where\n  zero : N\n\ndata T : Type 0 where\n  a b : T\n\n\
               abbrev plain : N\nplain = zero\n";
    let dir = std::env::temp_dir().join(format!("antt-no-key-for-depth-{}", std::process::id()));
    let recorded = |fault: Option<&str>| -> Vec<String> {
        let opts = CheckOptions {
            cache: Some(Cache {
                dir: dir.join(fault.unwrap_or("none")),
                threads: 0,
            }),
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        };
        let fault = Fault {
            declaration: fault.unwrap_or("nothing of this name").into(),
            at: FaultAt::KeyOutOfStack,
        };
        let c = check_with_fault(src, "M", &mut NoModules, opts, fault);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
        c.group_records.iter().map(|g| g.name.clone()).collect()
    };
    assert_eq!(recorded(None), ["N", "T", "plain"]);
    assert_eq!(recorded(Some("T")), ["N", "plain"]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A group whose elaboration looked at a table row and recorded no read of it is admitted all the
/// same, and leaves no record: the next run elaborates it again and installs the groups round it.
#[test]
fn a_group_with_an_unrecorded_read_is_admitted_and_leaves_no_record() {
    use crate::session::{Cache, Fault, FaultAt, check_with_fault};
    let src = "data N : Type 0 where\n  zero : N\n\nabbrev unread : N\nunread = zero\n\n\
               abbrev plain : N\nplain = zero\n";
    let dir = std::env::temp_dir().join(format!("antt-unrecorded-read-{}", std::process::id()));
    // (each declaration's name, and whether it was installed from a record)
    let run = |cache: &str, fault: &str| -> Vec<(String, bool)> {
        let opts = CheckOptions {
            cache: Some(Cache {
                dir: dir.join(cache),
                threads: 0,
            }),
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        };
        let fault = Fault {
            declaration: fault.into(),
            at: FaultAt::UnrecordedRead,
        };
        let c = check_with_fault(src, "M", &mut NoModules, opts, fault);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
        (c.decls.iter().map(|d| (d.name.clone(), d.reused))).collect()
    };
    let installed = |of: &[(String, bool)]| -> Vec<String> {
        (of.iter().filter(|d| d.1).map(|d| d.0.clone())).collect()
    };
    const NONE: &str = "nothing of this name";
    assert!(installed(&run("sound", NONE)).is_empty());
    assert_eq!(installed(&run("sound", NONE)), ["N", "unread", "plain"]);
    assert!(installed(&run("faulted", "plain")).is_empty());
    assert_eq!(installed(&run("faulted", NONE)), ["N", "unread"]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A group the front end refused before it had a name for it (the name itself was what it
/// refused) is reported all the same, under no name, and the module does not finish clean.
#[test]
fn a_refused_group_with_no_usable_name_is_still_reported() {
    let src = "let : Nope\n";
    let names = NameTable::unbranded(src);
    let mut entry = Entry::open(
        "M",
        &[],
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens");
    let err = ScopeError {
        span: Span::new(0, 3),
        message: "`let` cannot be a name".into(),
        kind: Default::default(),
    };
    let out = entry.submit_refused(&names, &[], err);
    assert!(out.minted.is_empty());
    let [rep] = out.reports.as_slice() else {
        panic!("one report: {:?}", out.reports)
    };
    assert_eq!((rep.name.as_str(), rep.status), ("", Status::Rejected));
    assert!(
        rep.errors
            .iter()
            .any(|e| e.message.finding().contains("cannot be a name"))
    );
    let fin = entry.finish(&names);
    assert_eq!(fin.report.decls.len(), 1);
    assert_eq!(
        &*fin.report.src, src,
        "the report carries the text its places point into"
    );
}

/// What reaches the session with a name of another table, or a place outside the text, is
/// refused in words and never indexed: a group whose fixity names a token past the table, and a
/// refused group's declared name minted by another table.
#[test]
fn a_name_of_another_table_is_refused_in_words() {
    use crate::session::entry::{Declared, DeclaredKind};
    let spoil: fn(&mut Scoped) = |g| {
        g.fixities.push((
            TokIx(u32::MAX - 1),
            crate::ast::Fixity {
                assoc: crate::cst::Assoc::Left,
                level: 6,
            },
        ))
    };
    let lone = (NAT.split("abbrev two :").next()).expect("the text before `two`");
    let (fin, _) = through_the_entry_spoiling("M", lone, &[], &mut NoModules, Some(("add", spoil)));
    let add = (fin.report.decls.iter().find(|d| d.name == "add")).expect("add is reported");
    assert_eq!(add.status, Status::Rejected);
    assert!(add.errors.iter().any(|e| {
        e.message
            .finding()
            .contains("the name table that came with it has only")
    }));
    // a Declared whose name another table minted
    let (src, other_src) = (
        "abbrev x : Nope\n",
        "a longer text, so that its tokens are past this one's: y z w",
    );
    let names = NameTable::unbranded(src);
    let mut other = NameTable::unbranded(other_src);
    for w in ["a", "longer", "text"] {
        let s = other_src.find(w).unwrap();
        other
            .name(&nm(w), Span::new(s, s + w.len()))
            .expect("a name");
    }
    let s = other_src.find("y").unwrap();
    let foreign = other.name(&nm("y"), Span::new(s, s + 1)).expect("a name");
    let mut entry = Entry::open(
        "M",
        &[],
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens");
    let out = entry.submit_refused(
        &names,
        &[Declared {
            name: foreign,
            kind: DeclaredKind::Def,
            private: false,
            fixity: None,
        }],
        ScopeError {
            span: Span::new(1 << 20, (1 << 20) + 1),
            message: "`Nope` is not in scope".into(),
            kind: Default::default(),
        },
    );
    assert!(out.minted.is_empty(), "the foreign name is left out");
    let refused = out.refused.expect("the front end is told of its bug");
    assert!(
        refused
            .message
            .finding()
            .contains("1 of the names it says the group declares is not in the name table"),
        "{refused:?}"
    );
    assert!(
        refused.message.finding().contains("outside the text"),
        "{refused:?}"
    );
    assert_eq!(
        out.reports.len(),
        1,
        "and the user's error is still reported: {:?}",
        out.reports
    );
}

/// The recording session mints what the real one mints: the same names with the same kinds IN THE
/// SAME ORDER, and both refuse a group or neither does. Here for groups that are admitted: a
/// record's fields after the record and before its clauses' names; a `mutual` block's clauses' names
/// after all its members' own.
#[test]
fn the_recording_session_mints_what_the_real_one_does() {
    let groups = both_sessions(
        "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Pt : Type 0 where
  infixl 6 ◌+◌
  px : ℕ
  ◌+◌ : ℕ → ℕ → ℕ

abbrev one : ℕ
one = suc zero

data B : Type 0 where
  t : B

record R : Type 0 where
  f : B
  g : B

mutual
  data E : Type 0 where
    ez : E
    es : O → E
  data O : Type 0 where
    os : E → O

mutual
  data X : Type 0 where
    x0 : X
    x1 : Y → X
  data Y : Type 0 where
    y1 : X → Y

abbrev mutual
  evenE : E → B
  evenE ez = t
  evenE (es y) = oddO y
  oddO : O → B
  oddO (os x) = evenE x
",
        None,
    );
    assert_eq!(groups.len(), 8);
    for (k, g) in groups.iter().enumerate() {
        g.agree(k);
        assert!(!g.refused, "group {k}");
        let admitted = g.reported.iter().all(|s| *s == Status::Admitted);
        assert!(
            admitted && !g.reported.is_empty(),
            "group {k}: {:?}",
            g.reported
        );
    }
    // (the real session's lists, said once in words that do not depend on the fake)
    assert_eq!(
        groups[1].real,
        [
            ("Pt", "Record"),
            ("px", "field 0 of Pt, None"),
            (
                "◌+◌",
                "field 1 of Pt, Some(Fixity { assoc: Left, level: 6 })"
            )
        ]
        .map(|(n, k)| (n.to_string(), k.to_string()))
    );
    assert_eq!(groups[3].names(), ["B", "t"]);
    assert_eq!(groups[4].names(), ["R", "f", "g"]);
    assert_eq!(groups[5].names(), ["E", "ez", "es", "O", "os"]);
    assert_eq!(groups[6].names(), ["X", "x0", "x1", "Y", "y1"]);
    assert_eq!(groups[7].names(), ["evenE", "oddO"]);
}

/// The recording session mints what the real one mints for groups that get past the checks and are
/// NOT admitted. One that the real session goes on to elaborate (rejected, skipped, or with a hole)
/// has the names, the kinds and the order of an admitted one. A `mutual` block that it turns away on
/// its syntax has the other order, each member's clauses' names with the member: here one whose
/// members do not spell the same list of level parameters, and one of mixed kinds.
#[test]
fn the_recording_session_mints_what_the_real_one_does_for_a_group_that_is_not_admitted() {
    let groups = both_sessions(
        "data B : Type 0 where
  t : B

abbrev bad : B
bad = B

record R : Type 0 where
  f : B
  g : t

data D : Type 0 where
  d : t → D

mutual
  data E : Type 0 where
    ez : E
    es : O → E
  data O : Type 0 where
    os : t → O

abbrev mutual
  p : B → B
  p x = q x
  q : B → B
  q x = B

mutual
  data Up {ℓ} : Type ℓ where
    up : Up
  data Dn : Type 0 where
    dn : Dn

abbrev mutual
  data M1 : Type 0 where
    m1 : M1
  mf : B
  mf = t
  data M2 : Type 0 where
    m2 : M2

record S : Type 0 where
  h : R

abbrev hole : B
hole = ?
",
        None,
    );
    assert_eq!(groups.len(), 10);
    use Status::{Admitted, HasHoles, Rejected, Skipped};
    for (k, g) in groups.iter().enumerate() {
        g.agree(k);
        assert!(!g.refused, "group {k}");
        let all = |s: Status| !g.reported.is_empty() && g.reported.iter().all(|r| *r == s);
        let expected = match k {
            0 => Admitted,
            8 => Skipped,
            9 => HasHoles,
            _ => Rejected,
        };
        assert!(all(expected), "group {k}: {:?}", g.reported);
    }
    assert_eq!(groups[2].names(), ["R", "f", "g"]);
    assert_eq!(groups[3].names(), ["D", "d"]);
    assert_eq!(groups[4].names(), ["E", "ez", "es", "O", "os"]);
    assert_eq!(groups[6].names(), ["Up", "up", "Dn", "dn"]);
    assert_eq!(groups[7].names(), ["M1", "m1", "mf", "M2", "m2"]);
    assert_eq!(groups[8].names(), ["S", "h"]);
}

/// The recording session mints what the real one mints for a group that `submit` rejects whole (here:
/// its level parameters are named `⊔`) or refuses (here: a declaration's type is no node of its
/// arena): each declaration's own names, and no fields for a record. It keeps such a group among `refused`, not among `submitted`. antt's scope
/// checker makes neither group, so each is made of a good one by hand.
#[test]
fn the_recording_session_mints_what_the_real_one_does_for_a_group_turned_away_by_the_checks() {
    const TEXT: &str = "data B : Type 0 where
  t : B

abbrev lub {a b} : Type (a ⊔ b) → Type (a ⊔ b)
lub A = A

record R {ℓ} : Type ℓ where
  f : B
  g : B

mutual
  data E {ℓ} : Type ℓ where
    ez : E
    es : O → E
  data O {ℓ} : Type ℓ where
    os : E → O
";
    /// every level parameter's token moved to the text's first `⊔`
    fn sign(tk: Toks<'_>, g: &mut Scoped) {
        let at = (0..tk.tokens().len() as u32)
            .map(TokIx)
            .find(|t| tk.text(*t) == "⊔")
            .expect("the text has one");
        g.levels.iter_mut().for_each(|l| *l = at);
        if let crate::scope::ScopedKind::Mutual(ms) = &mut g.kind {
            ms.iter_mut().for_each(|m| sign(tk, m));
        }
    }
    let groups = both_sessions(TEXT, Some(sign));
    assert_eq!(groups.len(), 4);
    for (k, g) in groups.iter().enumerate() {
        g.agree(k);
        // (rejected whole as the text's mistake: `refused` stays `None`. `B` has no level
        // parameter; `lub`, the record and the block each have one or two, all moved)
        assert!(!g.refused, "group {k}");
        let rejected = !g.reported.is_empty() && g.reported.iter().all(|s| *s == Status::Rejected);
        assert_eq!(rejected, k > 0, "group {k}: {:?}", g.reported);
        assert_eq!(
            g.fake_kept,
            if k > 0 { (1, 0) } else { (0, 1) },
            "group {k}"
        );
    }
    assert_eq!(groups[1].names(), ["lub"]);
    assert_eq!(groups[2].names(), ["R"]);
    assert_eq!(groups[3].names(), ["E", "ez", "es", "O", "os"]);
    /// a record's or a data type's type given as a node outside the arena
    fn outside(_tk: Toks<'_>, g: &mut Scoped) {
        match &mut g.kind {
            crate::scope::ScopedKind::Record(r) => r.ty = crate::ast::TmRef(u32::MAX),
            crate::scope::ScopedKind::Mutual(ms) => {
                if let crate::scope::ScopedKind::Data(d) = &mut ms[0].kind {
                    d.ty = crate::ast::TmRef(u32::MAX);
                }
            }
            _ => {}
        }
    }
    let groups = both_sessions(TEXT, Some(outside));
    assert_eq!(groups.len(), 4);
    for (k, g) in groups.iter().enumerate() {
        g.agree(k);
        assert_eq!(g.refused, k >= 2, "group {k}");
        assert_eq!(
            g.fake_kept,
            if k >= 2 { (1, 0) } else { (0, 1) },
            "group {k}"
        );
    }
    assert_eq!(groups[2].names(), ["R"]);
    assert_eq!(groups[3].names(), ["E", "ez", "es", "O", "os"]);
}

/// What one submit minted: each name with its kind, a constructor's with its data type's name, a
/// field's with its record's name and its fixity.
type Minted = Vec<(String, String)>;

/// One group as both sessions took it ([`both_sessions`]).
struct Taken {
    real: Minted,
    fake: Minted,
    /// the statuses the real session reported for it
    reported: Vec<Status>,
    /// [`crate::session::entry::Submitted::refused`] of the real session, and of the recording one
    refused: bool,
    fake_refused: bool,
    /// how many groups the recording session then holds as `refused`, and as `submitted`
    fake_kept: (usize, usize),
}

impl Taken {
    fn agree(&self, k: usize) {
        assert_eq!(self.real, self.fake, "group {k}");
        assert_eq!(self.refused, self.fake_refused, "group {k}: refused");
    }

    fn names(&self) -> Vec<&str> {
        self.real.iter().map(|(n, _)| n.as_str()).collect()
    }
}

/// `src`, which scopes, submitted group by group to the real session and to a recording one. Each group
/// meets a recording session of its own, seeded with the real one's rows so far: the real one enters
/// rows of its own, and the group's ids are the real one's. `alter`
/// changes each group before it is submitted.
fn both_sessions(src: &str, alter: Option<fn(Toks<'_>, &mut Scoped)>) -> Vec<Taken> {
    use crate::session::entry::Session;
    use crate::session::entry::testing::RecordingSession;
    let raw = crate::token::lex(src).expect("lexes");
    let toks = crate::layout::layout(src, raw).expect("lays out");
    let cst = crate::parse::parse(src, &toks, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let names = NameTable::from_toks(Toks::new(src, &toks));
    struct Both<'n, 's> {
        real: Entry<'static>,
        names: &'n NameTable<'s, 'static>,
        alter: Option<fn(Toks<'_>, &mut Scoped)>,
        taken: Vec<Taken>,
    }
    impl Admit for Both<'_, '_> {
        fn admit(
            &mut self,
            tk: Toks<'_>,
            globals: &mut GlobalTable,
            group: &Scoped,
        ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
            let mut group = group.clone();
            if let Some(alter) = self.alter {
                alter(tk, &mut group);
            }
            let mut fake = RecordingSession::on_stack(antt_terms::StackBudget::UNLIMITED);
            for e in &self.real.scope_table().entries {
                fake.seed(&e.name, e.kind);
            }
            let built = Built::from_scoper(group.clone(), self.real.identity());
            let real = self.real.submit(self.names, &built);
            let built = Built::from_scoper(group, fake.identity());
            let faked = Session::submit(&mut fake, self.names, &built);
            let line = |row: &dyn Fn(GlobalId) -> GlobalEntry,
                        out: &crate::session::entry::Submitted<'static>| {
                (out.minted.iter())
                    .map(|(n, g)| {
                        let kind = match row(*g).kind {
                            GlobalKind::Con { sort } => {
                                format!("constructor of {}", row(sort).name)
                            }
                            GlobalKind::Field {
                                record,
                                index,
                                fixity,
                                ..
                            } => format!("field {index} of {}, {fixity:?}", row(record).name),
                            k => format!("{k:?}"),
                        };
                        (self.names.text(*n).to_string(), kind)
                    })
                    .collect::<Vec<_>>()
            };
            self.taken.push(Taken {
                real: line(&|g| self.real.global(g).expect("a row").clone(), &real),
                fake: line(
                    &|g| Session::global(&fake, g).expect("a row").clone(),
                    &faked,
                ),
                reported: real.reports.iter().map(|r| r.status).collect(),
                refused: real.refused.is_some(),
                fake_refused: faked.refused.is_some(),
                fake_kept: (fake.refused.len(), fake.submitted.len()),
            });
            *globals = self.real.scope_table().clone();
            Ok(real.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect())
        }
        fn unscoped(
            &mut self,
            _tk: Toks<'_>,
            _globals: &mut GlobalTable,
            _file: FileId,
            _group: Option<TokIx>,
            _names: &[(TokIx, GlobalKind, Option<Span>)],
            err: &ScopeError,
        ) -> Vec<(TokIx, GlobalId)> {
            panic!("the test's text scopes: {err:?}")
        }
    }
    let real = Entry::open(
        "M",
        &[],
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens");
    let mut table = real.scope_table().clone();
    let prelude = std::sync::Arc::new(real.prelude().clone());
    let mut both = Both {
        real,
        names: &names,
        alter,
        taken: Vec::new(),
    };
    {
        let mut scoper = Scoper::new(
            src,
            &toks,
            &cst,
            FileId(0),
            &mut table,
            antt_terms::StackBudget::UNLIMITED,
        )
        .named("M");
        for i in &prelude.names {
            scoper.import(i.clone());
        }
        scoper.qualify("Prim", std::sync::Arc::clone(&prelude));
        scoper.file(&cst.file, &mut both).expect("scopes");
    }
    both.taken
}

/// With every name good and only the error's place outside the text, the front end is told of
/// that alone.
#[test]
fn only_the_place_of_a_refused_groups_error_is_outside_the_text() {
    use crate::session::entry::{Declared, DeclaredKind};
    let src = "abbrev x : Nope\n";
    let mut names = NameTable::unbranded(src);
    let x = names.name(&nm("x"), Span::new(7, 8)).expect("a name");
    let mut entry = Entry::open(
        "M",
        &[],
        &mut NoModules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens");
    let out = entry.submit_refused(
        &names,
        &[Declared {
            name: x,
            kind: DeclaredKind::Def,
            private: false,
            fixity: None,
        }],
        ScopeError {
            span: Span::new(1 << 20, (1 << 20) + 1),
            message: "`Nope` is not in scope".into(),
            kind: Default::default(),
        },
    );
    assert_eq!(out.minted.len(), 1);
    let refused = out.refused.expect("told").message.finding();
    assert!(
        refused.contains("the place of its error is outside the text"),
        "{refused}"
    );
    assert!(!refused.contains("of the names"), "{refused}");
}

/// A term that is part of itself is refused, and the check comes back: nothing that walks a term
/// by its parts is then asked to.
#[test]
fn a_term_that_is_part_of_itself_is_refused() {
    use crate::ast::{Arg, Tm, TmRef};
    let cyclic: fn(&mut Scoped) = |g| {
        // the first application becomes an application of itself to itself
        let k = (0..g.ast.len() as u32)
            .find(|k| matches!(g.ast.get(TmRef(*k)), Tm::App(..)))
            .expect("add's clauses have an application");
        g.ast
            .replace(TmRef(k), Tm::App(TmRef(k), Arg::Explicit(TmRef(k))));
    };
    let (fin, _) = through_the_entry_spoiling("M", NAT, &[], &mut NoModules, Some(("add", cyclic)));
    let add = (fin.report.decls.iter().find(|d| d.name == "add")).expect("add is reported");
    assert_eq!(add.status, Status::Rejected);
    assert!(
        add.errors
            .iter()
            .any(|e| e.message.finding().contains("a term is part of itself")),
        "{:?}",
        add.errors
    );
}

const KEYED: &str = "pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub record P (X : Type 0) : Type 0 where
  pub fst : X
  pub snd : X

mod _ (A : Type 0) (a : A) where
  abbrev pub keep : (B C : Type 0) (f : B → C) → B → C
  keep B C f = λ b. let c = f b in c

  abbrev pub twice : P A → P A
  twice p = go p where
    go : P A → P A
    go q = record { fst = q.snd ; snd = a }

abbrev pub pred : ℕ → ℕ
pred n = elim n [ zero ↦ zero | suc m ↦ m ]

abbrev pub pair : ℕ × ℕ → ℕ
pair = λ (x , y). let (u , v) = (y , x) in u

abbrev pub k2 : ℕ → ℕ → ℕ
k2 = λ (x y : ℕ). x

abbrev pub Line : (A : Type 0) (a b : A) → Type 0
Line A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev pub tr : (A B : Type 0) (p : Line A A B) → A → B
tr A B p x = coe 0 1 (i. p i) x

abbrev pub cmp : (A : Type 0) (a b c : A) → Line A a b → Line A b c → Line A a c
cmp A a b c p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ j. q j ]

mod _ (B : Type 0) where
  abbrev pub again : B → B
  again b = b
";

/// The scoped groups of `text`, as a session that checks nothing receives them one by one, handed
/// to `f` with the text's names and the name each global of the text has.
fn with_scoped_groups_of<R>(
    text: &str,
    f: impl FnOnce(
        &NameTable<'_, 'static>,
        &(dyn Fn(GlobalId) -> std::sync::Arc<str> + Sync),
        Vec<&Scoped>,
    ) -> R,
) -> R {
    use crate::session::entry::Session;
    use crate::session::entry::testing::RecordingSession;
    let raw = crate::token::lex(text).expect("lexes");
    let toks = crate::layout::layout(text, raw).expect("lays out");
    let cst = crate::parse::parse(text, &toks, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let names = NameTable::from_toks(Toks::new(text, &toks));
    struct Through<'n, 's>(RecordingSession<'static>, &'n NameTable<'s, 'static>);
    impl Admit for Through<'_, '_> {
        fn admit(
            &mut self,
            tk: Toks<'_>,
            globals: &mut GlobalTable,
            group: &Scoped,
        ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
            self.1.toks().tokens().grow_as(tk.tokens());
            let built = Built::from_scoper(group.clone(), self.0.identity());
            let out = self.0.submit(self.1, &built);
            for (_, g) in &out.minted {
                let e = self.0.global(*g).expect("minted").clone();
                assert_eq!(globals.push(e), *g);
            }
            Ok(out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect())
        }
        /// (a group the scope checker refused is told to the session with its names, as a front
        /// end does, and the text goes on)
        fn unscoped(
            &mut self,
            _tk: Toks<'_>,
            globals: &mut GlobalTable,
            _file: FileId,
            _group: Option<TokIx>,
            names: &[(TokIx, GlobalKind, Option<Span>)],
            err: &ScopeError,
        ) -> Vec<(TokIx, GlobalId)> {
            use crate::session::entry::{Declared, DeclaredKind};
            let declared: Vec<Declared<'static>> = (names.iter())
                .map(|(t, kind, _)| Declared {
                    name: self.1.of_token(*t),
                    kind: match kind {
                        GlobalKind::Sort => DeclaredKind::Sort,
                        GlobalKind::Record => DeclaredKind::Record,
                        GlobalKind::Con { .. } => DeclaredKind::Con,
                        _ => DeclaredKind::Def,
                    },
                    private: false,
                    fixity: None,
                })
                .collect();
            let out = self.0.submit_refused(self.1, &declared, err.clone());
            for (_, g) in &out.minted {
                let e = self.0.global(*g).expect("minted").clone();
                assert_eq!(globals.push(e), *g);
            }
            out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect()
        }
    }
    let mut table = GlobalTable::default();
    let mut through = Through(
        RecordingSession::on_stack(antt_terms::StackBudget::UNLIMITED),
        &names,
    );
    Scoper::new(
        text,
        &toks,
        &cst,
        FileId(0),
        &mut table,
        antt_terms::StackBudget::UNLIMITED,
    )
    .file(&cst.file, &mut through)
    .expect("scopes");
    let session = &through.0;
    let name_of = |g: GlobalId| -> std::sync::Arc<str> {
        session
            .global(g)
            .expect("a global of this text")
            .name
            .as_str()
            .into()
    };
    f(
        &names,
        &name_of,
        session.submitted.iter().map(|b| b.scoped()).collect(),
    )
}

/// The key of each group of `text`, taken with no context, beside the group's first name.
fn keys_of(text: &str) -> Vec<(String, String)> {
    with_scoped_groups_of(text, |names, name_of, groups| {
        groups
            .iter()
            .map(|g| {
                let (key, _, _) =
                    crate::incr::key::GroupKey::begin(names.toks(), name_of, b"", UNLIMITED)
                        .finish(g);
                (
                    names.toks().text(g.declared_names()[0]).to_string(),
                    key.expect("hashed").to_hex(),
                )
            })
            .collect()
    })
}

/// What a cache key hashes for a use of a local variable is the distance its own walk counts from
/// the use to its binder, and that distance is the number the use's de Bruijn index was when a use
/// carried one. These are the keys of the groups of a fixed text (module parameters, repeated Π and
/// λ binders, λ, a tuple λ, let, a tuple let, a where-function that uses its clause's and its
/// module's variables, a record's fields, an elim's case variables, an extension type's dimension,
/// a coe line, hcom tubes; not `∀` in a cofibration, which no fixture or library writes either),
/// taken with no context while the index still existed: the walk alone reproduces them. (A key in
/// use also holds this build's stamp, so a user's keys change with every build; what this pins is
/// the walk. It will fail on any change to what a key is made of: then say so and pin anew.)
/// The last group, `again`, stands in a second `mod _` block after groups outside any, so its
/// key also pins the block's NUMBER, which a key hashes; that key was read off the scope checker
/// after the index was gone.
#[test]
fn the_keys_of_a_fixed_text_are_what_they_were() {
    let keys = keys_of(KEYED);
    let want: &[(&str, &str)] = &[
        (
            "ℕ",
            "8c102d21d57e7a0d60e2db06bd0ad3b12285aa552cde5127e67f37511871821b",
        ),
        (
            "P",
            "c981a580a80ebca919a73a8c7a2d4b79e616fb6acb6c41e72d7c0524cba03ce7",
        ),
        (
            "keep",
            "d1e78dccebccf49052067d0cf1c5a3eddb93ae87d708d988a36fb222c77501fc",
        ),
        (
            "twice",
            "71262cb001a7f020fd0d09ed96f7cf6c3e451ec8ab9957ddb3c5ff41cf67e0a7",
        ),
        (
            "pred",
            "fdc48891e2f7731d999845ee2f97f1982317a0ab923b9de2f50fa020763d12d7",
        ),
        (
            "pair",
            "5573b4f1845770cd5b2730feda296ddecdb373d090351d6d93b6212fc230e19d",
        ),
        (
            "k2",
            "e7183ff930d02e4a7f899833dff4239329216f8ee7bdf1b81b6b5d3620bc7ed1",
        ),
        (
            "Line",
            "754a4279680a665449b5ae8f6d9b569c9f6a15bf807e976c643d7175bc23bafa",
        ),
        (
            "tr",
            "709be586db169ea505e73d6648e327d7d454e7c47b40f4b794500ed54980905a",
        ),
        (
            "cmp",
            "a2f3542e350a198db3fde0760d4a2d1166ca9281447809235533b33226b40c14",
        ),
        (
            "again",
            "b5d936229a51a2bf3df000b84a2496264e57a854b0f17f9959a12841357700a9",
        ),
    ];
    let got: Vec<(&str, &str)> = keys.iter().map(|(n, k)| (n.as_str(), k.as_str())).collect();
    assert_eq!(
        got, want,
        "the key of a group of the fixed text is not what it was. Either what a key is made of changed: if that is meant, say so in the change and pin the new keys. Or the walk's count of binders changed, which is a bug."
    );
}

/// A key takes the token of a named hole as it is written. Only a likeness drops the token's `?` (`incr/key.rs`, `Head::Hole`).
#[test]
fn the_key_of_a_group_with_a_named_hole_is_what_it_was() {
    let keys = keys_of("data ℕ : Type 0 where\n  zero : ℕ\n\nh : ℕ\nh = ?q\n");
    let (name, key) = keys.last().expect("the key of `h`");
    assert_eq!(
        (name.as_str(), key.as_str()),
        (
            "h",
            "4f52406e802405445d8a044bc848d59159d2b533955c63a0302afdcf01177ce3"
        )
    );
}

/// Tuple patterns in tuple patterns, under a λ and in a `let`: the key takes their binders from left to right,
/// the inner ones where they stand. (The keys were taken from the recursion that pushed them
/// before it became a loop.)
#[test]
fn the_keys_of_nested_tuple_patterns_are_what_they_were() {
    let keys = keys_of(
        "pub data N : Type 0 where\n  zero : N\n\nabbrev pub f : N\nf = λ ((a , b) , (c , (d , e))). d\n\n\
         abbrev pub g : N\ng = let ((a , b) , (c , (d , e))) = zero in b\n",
    );
    let got: Vec<(&str, &str)> = keys.iter().map(|(n, k)| (n.as_str(), k.as_str())).collect();
    let want = [
        (
            "N",
            "024a21759097cb0c49e3225991ff5623286f09794b0752b804d2589bbbe39f9c",
        ),
        (
            "f",
            "2ba7049eaf71826884c38bb044747255a0c653ba4ee93f65e977feb4b7c7d4bf",
        ),
        (
            "g",
            "c0b3aa4a3ae2e040b41ad20ad251a5602e3e9eeee12cab501ba70b599bb2509c",
        ),
    ];
    assert_eq!(got, want);
}

/// The key's walk does not double at each level of a nest of groups.
#[test]
fn a_nest_of_binder_groups_takes_a_key() {
    for (opens, closes) in [
        ("(a b : ", ") → Type 0"),
        ("λ (a b : ", "). Type 0"),
        ("(a b : ", ") × Type 0"),
    ] {
        let nest = format!("{}Type 0{}", opens.repeat(60), closes.repeat(60));
        assert_eq!(keys_of(&format!("f : Type 1\nf = {nest}\n")).len(), 1);
    }
}

/// Groups of repeated binders within the types of groups of repeated binders: Π in Π, a λ with typed
/// repeats in Π, three deep, and in a `mod _` block's telescope.
#[test]
fn the_keys_of_groups_within_groups_are_what_they_were() {
    let keys = keys_of(
        "pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub Q : ℕ → ℕ → Type 0
Q m n = ℕ

abbrev pub nest : (x y : ℕ) (p q : (a b : ℕ) (c d : Q a x) → Q b y) → Q x y
nest x y p q = x

abbrev pub lam : (x y : ℕ) (f g : Q x ((λ (a b : ℕ) (c d : Q a y). b) x y x y)) → ℕ
lam x y f g = y

abbrev pub three : (x y : ℕ) (p q : (a b : Q x y) (r s : (c d : Q a y) → Q b c) → Q x b) → ℕ
three x y p q = y

mod _ (x y : ℕ) (p q : (a b : Q x y) → Q y a) where
  abbrev pub under : (r s : (c d : Q x y) → Q c x) → ℕ
  under r s = x
",
    );
    let want = [
        (
            "ℕ",
            "8c102d21d57e7a0d60e2db06bd0ad3b12285aa552cde5127e67f37511871821b",
        ),
        (
            "Q",
            "f9733de4f6275d91620e2297bd666d347bee4264d4ce33e6761e1d66c4b16ccd",
        ),
        (
            "nest",
            "8c0cb251bc6d6ddc6c9876c84421cb0b09e1351a5c14cd03f5120ba9a0cbcfe9",
        ),
        (
            "lam",
            "4387ff0b9d20e1b43e8760b8a961c900e0bdcf934e0808f35643f059a7fe4eb4",
        ),
        (
            "three",
            "d3d3ef94b0948dbf792c436a59f5f306a66021fa7c74c95870c9df5faa981fc3",
        ),
        (
            "under",
            "37d014461081270c244afdc5bd58bae43726595661bd11f56653c883c9ade733",
        ),
    ];
    let got: Vec<(&str, &str)> = keys.iter().map(|(n, k)| (n.as_str(), k.as_str())).collect();
    assert_eq!(
        got, want,
        "as in `the_keys_of_a_fixed_text_are_what_they_were`"
    );
}

/// A `mod _` block takes its number when it is ENTERED, whether or not its header is then made:
/// of four blocks of which the second's header is refused at its FIRST check (its parameter repeats
/// its enclosing block's) and the third's at its last (its telescope names nothing in scope), the
/// first and the fourth are blocks 0 and 3 (their groups say so, and a cache key hashes it). The
/// scope checker counts that way and so does the builder it builds through
/// ([`crate::build::Builder::module_group`]).
#[test]
fn a_refused_module_header_keeps_its_number() {
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n\nmod _ (a : ℕ) where\n  abbrev one : ℕ\n  one = a\n\n  mod _ (a : ℕ) where\n    abbrev inner : ℕ\n    inner = a\n\nmod _ (b : Nope) where\n  abbrev two : ℕ\n  two = zero\n\nmod _ (c : ℕ) where\n  abbrev three : ℕ\n  three = c\n";
    let blocks: Vec<(String, Vec<u32>)> = with_scoped_groups_of(text, |names, _, groups| {
        groups
            .iter()
            .map(|g| {
                (
                    names.toks().text(g.declared_names()[0]).to_string(),
                    g.modules.iter().map(|(id, _, _)| id.0).collect(),
                )
            })
            .collect()
    });
    let of = |n: &str| {
        blocks
            .iter()
            .find(|(name, _)| name == n)
            .map(|(_, ids)| ids.clone())
    };
    assert_eq!(of("ℕ"), Some(vec![]), "{blocks:?}");
    assert_eq!(of("one"), Some(vec![0]), "{blocks:?}");
    // (the two refused blocks' bodies reach no group)
    assert_eq!(of("inner"), None, "{blocks:?}");
    assert_eq!(of("two"), None, "{blocks:?}");
    assert_eq!(of("three"), Some(vec![3]), "{blocks:?}");
}

/// Two forms are nested by a LOOP in the operator resolver, so that nothing has gone down them
/// with a stack probe before the key's walk and the check that every use is bound: a run of
/// restrictions `A [φ ↦ u] [ψ ↦ v] …` and a chain of a left-associative operator
/// `a + b + a + b …`. Both walks take each as a loop that writes what the recursive walk it
/// replaced wrote: the keys below are that walk's (read on a large stack before the loops
/// existed), for a short run whose parts differ, so that a wrong order shows, and for a long one
/// that does not read the same backward; and the long ones are walked on a thread with 256 KiB
/// of stack, where a frame per link overflows.
#[test]
fn runs_the_resolver_nests_by_a_loop_keep_their_keys_and_take_no_stack() {
    // (parenthesized: written bare after `(i : 𝕀) →` the outermost restriction becomes the
    // extension type's own system and the run is one shorter)
    let restrictions = |n: usize| {
        format!(
            "abbrev pub Line : (A : Type 0) (a b : A) → Type 0\nLine A a b = (i : 𝕀) → (A{})\n",
            " [ i = 0 ↦ a ] [ i = 1 ↦ b ]".repeat(n)
        )
    };
    let operators = |n: usize| {
        format!(
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\nabbrev pub sum : ℕ → ℕ → ℕ\nsum a b = a + b{}\n",
            " + a + b".repeat(n)
        )
    };
    let key_of = |text: &str, name: &str| -> String {
        (keys_of(text).into_iter())
            .find(|(n, _)| n == name)
            .expect("the group")
            .1
    };
    assert_eq!(
        key_of(&restrictions(1), "Line"),
        "205cd12f1c11480c06fcc56211155d6afae8a074969674d571fa9ea59feafb3c"
    );
    assert_eq!(
        key_of(&operators(1), "sum"),
        "10d9d7be2bdc9071cfc16fbd30843d167e2b45b8dee8b3ea62822ced7011e6ca"
    );
    let (long_r, long_o) = (restrictions(25_000), operators(25_000));
    // (lexing, parsing and scope checking on a large stack, and the long keys once there; then
    // only the two walks on the small one)
    antt_terms::with_large_stack(move |_| {
        for (text, name, pin) in [
            (
                &long_r,
                "Line",
                "68f78cf9910e7676b07d478ccc388debd86f198eb110e7e3719ee1e7f13bed95",
            ),
            (
                &long_o,
                "sum",
                "45263613f7abf8807074bcf842baac199ce94f4c6c8e339735a60702a65ea8a5",
            ),
        ] {
            with_scoped_groups_of(text, |names, name_of, groups| {
                let group = *(groups.iter())
                    .find(|g| names.toks().text(g.declared_names()[0]) == name)
                    .expect("the group");
                let (key, _, _) =
                    crate::incr::key::GroupKey::begin(names.toks(), name_of, b"", UNLIMITED)
                        .finish(group);
                assert_eq!(key.expect("hashed").to_hex(), pin, "{name}");
                std::thread::scope(|s| {
                    std::thread::Builder::new()
                        .name("runs_the_resolver_nests_by_a_loop_take_no_stack".into())
                        .stack_size(256 << 10)
                        .spawn_scoped(s, || {
                            assert_eq!(
                                crate::incr::key::GroupKey::scoping_fault(
                                    names.toks(),
                                    name_of,
                                    group,
                                    UNLIMITED
                                ),
                                None
                            );
                            crate::incr::key::GroupKey::begin(
                                names.toks(),
                                name_of,
                                b"",
                                UNLIMITED,
                            )
                            .finish(group);
                        })
                        .expect("a thread")
                        .join()
                        .expect("the two walks")
                })
            })
        }
    });
}

/// A group too deep for the stack that is left has no key, and `scoping_fault` says so too. (The
/// walk runs outside any task. Without its stack check it overflows this thread, which aborts the
/// test run.)
#[test]
fn a_group_too_deep_for_the_stack_has_no_key() {
    use crate::incr::key::{GroupKey, NoKey};
    const STACK: usize = 2 * antt_terms::StackBudget::MARGIN;
    let nest_to = |deep: usize, open: &str, inner: &str, close: &str| {
        format!("{}{inner}{}", open.repeat(deep), close.repeat(deep))
    };
    let nest = |open: &str, inner: &str, close: &str| nest_to(50_000, open, inner, close);
    // (the walk's frames at a level and at a cofibration are small)
    let deeper = |open: &str, inner: &str, close: &str| nest_to(200_000, open, inner, close);
    let texts = [
        format!("abbrev f : N → N\nf x = {}\n", nest("suc (", "x", ")")),
        format!("abbrev f : N → N\nf {} = zero\n", nest("(suc ", "x", ")")),
        format!("abbrev f : Type {}\nf = f\n", deeper("(", "0", " ⊔ 0)")),
        format!(
            "abbrev f : (i : 𝕀) → N [ {} ↦ zero ]\nf = f\n",
            deeper("(", "i = 0", " ∧ i = 0)")
        ),
        format!(
            "abbrev f : N → N\nf x = let {} = x in zero\n",
            nest("(_ , ", "y", ")")
        ),
    ];
    antt_terms::with_large_stack(move |_| {
        for text in texts {
            let text = format!("data N : Type 0 where\n  zero : N\n  suc : N → N\n\n{text}");
            with_scoped_groups_of(&text, |names, name_of, groups| {
                let group = *groups.last().expect("f");
                std::thread::scope(|s| {
                    std::thread::Builder::new()
                        .stack_size(STACK)
                        .spawn_scoped(s, || {
                            let budget = antt_terms::StackBudget::at_thread_entry(STACK);
                            let unbound =
                                GroupKey::scoping_fault(names.toks(), name_of, group, budget);
                            let what: String = text.chars().skip(48).take(30).collect();
                            assert!(
                                matches!(unbound, Some(NoKey::TooDeep(_))),
                                "{what}: {unbound:?}"
                            );
                            let key = GroupKey::begin(names.toks(), name_of, b"", budget);
                            let key = key.finish_checked(group);
                            let key = key.map(|(key, ..)| key.expect("hashed").to_hex());
                            assert!(matches!(key, Err(NoKey::TooDeep(_))), "{what}: {key:?}");
                        })
                        .expect("a thread")
                        .join()
                        .expect("the two walks")
                })
            })
        }
    });
}

/// [`replayed_through_the_builder`] for a text that imports nothing but the prelude: how many of
/// its groups were rebuilt. Panics if the text cannot be driven.
pub(super) fn replayed_text(src: &str) -> usize {
    let run = |builder: Option<antt_terms::StackBudget>| {
        driven(
            "M",
            src,
            None,
            &mut NoModules,
            None,
            builder,
            CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
            None,
        )
        .expect("the text lexes, lays out, parses and scopes as a whole")
    };
    let (plain, _, _, _) = run(None);
    let (built, _, _, n) = run(Some(antt_terms::StackBudget::UNLIMITED));
    let line = |d: &crate::session::DeclReport| {
        (
            d.name.clone(),
            d.status,
            d.steps.elaboration,
            d.steps.kernel,
            d.errors
                .iter()
                .map(|e| e.message.finding())
                .collect::<Vec<_>>(),
        )
    };
    assert_eq!(
        built.report.decls.iter().map(line).collect::<Vec<_>>(),
        plain.report.decls.iter().map(line).collect::<Vec<_>>()
    );
    n
}

// ------------------------------------------------------------------ records through the entry

use crate::session::entry::{Finished, Records};

/// Run `f` with every driver made on this thread beginning the named module before the group that
/// declares the named name ([`Driver::modules_at`]).
fn in_modules<R>(at: &'static [(&'static str, &'static str)], f: impl FnOnce() -> R) -> R {
    MODULES_AT.set(at);
    let r = f();
    MODULES_AT.set(&[]);
    r
}

/// `src`, which imports nothing, driven through an entry opened under `module` with `earlier`.
fn recorded(module: &str, src: &str, earlier: &[&[u8]]) -> Finished {
    driven(
        module,
        src,
        Some(&[]),
        &mut NoModules,
        None,
        None,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        Some(Records { earlier }),
    )
    .expect("the text lexes, lays out, parses and scopes as a whole")
    .0
}

/// What is printed while a module of an entry is submitted is printed for a reader of THAT module:
/// after [`Entry::next_module`] the new module's own items are bare, and those of the module
/// before it, which it can name, are whole.
#[test]
fn after_next_module_the_new_modules_items_are_the_bare_ones() {
    let src = "data A : Type 0 where\n  a : A\n\nabbrev badA : A\nbadA = A\n\n\
               data B : Type 0 where\n  b : B\n\nabbrev badB : B\nbadB = a\n";
    let fin = in_modules(&[("B", "lib.Second")], || recorded("lib.First", src, &[]));
    let said = |name: &str| {
        let d = (fin.report.decls.iter().find(|d| d.name == name)).expect("reported");
        d.errors[0].message.finding()
    };
    let first = said("badA");
    assert!(first.contains("`A`") && !first.contains("lib."), "{first}");
    let second = said("badB");
    assert!(
        second.contains("`B`")
            && second.contains("`lib.First.A`")
            && !second.contains("lib.Second."),
        "{second}"
    );
}

/// After [`Entry::next_module`] the instances of the module before are no candidates.
#[test]
fn after_next_module_the_earlier_modules_instances_are_not_looked_up() {
    let src = "data A : Type 0 where\n  a : A\n\ninstance it : A\nit = a\n\nf : ⦃x : A⦄ → A\nf = a\n\n\
               first : A\nfirst = f\n\nsecond : A\nsecond = f\n";
    let fin = in_modules(&[("second", "lib.Second")], || {
        recorded("lib.First", src, &[])
    });
    let refused = |name: &str| {
        let d = (fin.report.decls.iter().find(|d| d.name == name)).expect("reported");
        !d.errors.is_empty()
    };
    assert_eq!((refused("first"), refused("second")), (false, true));
}

#[test]
fn after_next_module_an_axiom_is_accepted_and_listed_under_the_module_that_declares_it() {
    let src = "axiom a : Unit {0}\n\naxiom b : Unit {0}\n";
    for (accepted, lacks) in [("lib.First.b", true), ("lib.Second.b", false)] {
        let axioms = ["lib.First.a", accepted].map(str::to_string).to_vec();
        let opts = CheckOptions {
            axioms: crate::session::AcceptedAxioms::Only(axioms),
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        };
        let (none, nothing) = (&mut NoModules, Some(&[][..]));
        let fin = in_modules(&[("b", "lib.Second")], || {
            driven("lib.First", src, nothing, none, None, None, opts, None)
        });
        let fin = fin.expect("it scopes").0;
        let listed = Vec::from_iter(fin.axioms().iter().map(|it| it.whole_name()));
        assert_eq!(listed, ["lib.First.a", "lib.Second.b"]);
        let not = Vec::from_iter(fin.report.not_accepted.iter().map(|it| it.whole_name()));
        assert_eq!(not, &["lib.Second.b"][..usize::from(lacks)]);
    }
}

/// After [`Entry::next_module`] a name of the elaborator's has the module that declares the item: the earlier module for an earlier module's item, the new one for its own.
#[test]
fn after_next_module_a_name_has_the_module_that_declares_the_item() {
    let src = "pub data A : Type 0 where\n  a : A\n\n\
               pub data B : Type 0 where\n  b : B\n\nabbrev badB : B\nbadB = a\n\nabbrev badA : A\nbadA = b\n\n\
               data C : Type 0 where\n  c : C\n\nabbrev badC : C\nbadC = b\n";
    let fin = in_modules(&[("B", "lib.Second"), ("C", "lib.Third")], || {
        recorded("lib.First", src, &[])
    });
    let owner = |name: &str| -> (String, Option<String>) {
        let d = (fin.report.decls.iter().find(|d| d.name == name)).expect("reported");
        let Some(crate::matter::Matter::ConstructorOfWrongType(finding)) =
            d.errors[0].message.matter()
        else {
            panic!("{}", d.errors[0].words())
        };
        let crate::matter::constructor_of_wrong_type::Finding::OfAnotherDataType { of, .. } =
            &**finding
        else {
            panic!("{finding:?}")
        };
        let item = &of.0[0];
        (
            item.whole().expect("known").to_string(),
            item.module().map(str::to_string),
        )
    };
    assert_eq!(
        owner("badB"),
        ("lib.First.A".to_string(), Some("lib.First".to_string()))
    );
    assert_eq!(
        owner("badA"),
        ("lib.Second.B".to_string(), Some("lib.Second".to_string()))
    );
    // (from a third module, the second's)
    assert_eq!(
        owner("badC"),
        ("lib.Second.B".to_string(), Some("lib.Second".to_string()))
    );
}

/// In a later module of an entry, a variable of a goal's context that is spelled like the first segment of an earlier
/// module's name keeps its name. An item of that module is printed beside it behind `package.`, which the variable
/// does not hide.
#[test]
fn a_variable_spelled_like_an_earlier_modules_library_keeps_its_name() {
    let src = "pub data A : Type 0 where\n  a : A\n\nabbrev h1 : A → A\nh1 mid = ?\n\n\
               pub data B : Type 0 where\n  b : B\n\n\
               data C : Type 0 where\n  c : C\n\nabbrev h3 : A → B → A\nh3 mid y = ?\n";
    // the lines of the one goal of `name`: the variable, its type, the note
    let context = |fin: &Finished, name: &str| -> Vec<(String, String, String)> {
        let d = (fin.report.decls.iter().find(|d| d.name == name)).expect("reported");
        let [goal] = d.goals.as_slice() else {
            panic!("{name}: one goal, not {}", d.goals.len())
        };
        (goal.context.iter())
            .map(|e| {
                let ty = e.ty.as_ref().expect("a variable has a type").glued.clone();
                (e.name.clone(), ty, e.note.clone().unwrap_or_default())
            })
            .collect()
    };
    let line =
        |name: &str, ty: &str, note: &str| (name.to_string(), ty.to_string(), note.to_string());
    let fin = in_modules(&[("B", "mid.Second"), ("C", "one.Third")], || {
        recorded("one.First", src, &[])
    });
    assert_eq!(context(&fin, "h1"), [line("mid", "A", "")]);
    assert_eq!(
        context(&fin, "h3"),
        [
            line("mid", "one.First.A", ""),
            line("y", "package.mid.Second.B", "")
        ]
    );
}

/// The mark for another module's private item goes by the rows and the modules' names alone. So in a later module of
/// an entry an earlier module's private item is marked, though the group can mention it. One that is `pub` is whole.
#[test]
fn in_a_later_module_of_an_entry_an_earlier_modules_private_item_is_marked() {
    let src = "data A : Type 0 where\n  a : A\n\npub data O : Type 0 where\n  o : O\n\n\
               data B : Type 0 where\n  b : B\n\nabbrev h : A → O → B\nh x y = ?\n";
    let fin = in_modules(&[("B", "lib.Second")], || recorded("lib.First", src, &[]));
    let d = (fin.report.decls.iter().find(|d| d.name == "h")).expect("reported");
    let types: Vec<&str> = (d.goals[0].context.iter())
        .map(|e| e.ty.as_ref().expect("a variable has a type").glued.as_str())
        .collect();
    assert_eq!(types, ["‹private lib.First.A›", "lib.First.O"]);
}

/// A binder INSIDE a printed type may be spelled like the first segment of a whole name that the type prints: under a binder `mid` the
/// item is written `package.mid.Second.B`, which the binder does not hide. (Guards against a primed binder.)
#[test]
fn a_binder_inside_a_printed_type_may_be_spelled_like_the_library_of_a_type_that_it_prints() {
    let src = "pub data A : Type 0 where\n  a : A\n\npub data P : A → Type 0 where\n  p : (x : A) → P x\n\n\
               pub data B : Type 0 where\n  b : B\n\n\
               data C : Type 0 where\n  c : C\n\nabbrev q : (mid : A) → P mid → B\nq mid x = b\n\n\
               abbrev bad : A\nbad = q\n";
    let said = |second: &'static [(&'static str, &'static str)]| {
        let fin = in_modules(second, || recorded("one.First", src, &[]));
        let d = (fin.report.decls.iter().find(|d| d.name == "bad")).expect("reported");
        d.errors[0].message.finding()
    };
    let said = said(&[("B", "mid.Second"), ("C", "one.Third")]);
    assert!(
        said.starts_with(
            "expected type `one.First.A`, but this has type `(mid : one.First.A) → one.First.P mid → package.mid.Second.B`"
        ),
        "{said}"
    );
}

/// Each module's pack.
fn packs(fin: &Finished) -> Vec<Vec<u8>> {
    (fin.records.iter())
        .map(|r| r.bytes.clone().expect("the pack reads back"))
        .collect()
}

fn slices(packs: &[Vec<u8>]) -> Vec<&[u8]> {
    packs.iter().map(Vec::as_slice).collect()
}

/// What a run reports of each declaration, but for whether it was installed.
#[expect(clippy::type_complexity, reason = "a test's one comparison")]
fn report_lines(
    fin: &Finished,
) -> Vec<(
    String,
    Span,
    Status,
    u64,
    u64,
    Vec<(Span, String)>,
    Vec<(Span, String)>,
    Vec<String>,
)> {
    (fin.report.decls.iter())
        .map(|d| {
            (
                d.name.clone(),
                d.span,
                d.status,
                d.steps.elaboration,
                d.steps.kernel,
                d.errors
                    .iter()
                    .map(|e| (e.span, e.message.finding()))
                    .collect(),
                d.notes.clone(),
                d.depends_on_unadmitted.clone(),
            )
        })
        .collect()
}

/// Everything the kernel holds after a run: each item's name and hashes, in admission order by kind.
pub(super) fn kernel_items(fin: &Finished) -> Vec<(String, String, String)> {
    let g = &fin.globals;
    // (ids go by who did the work)
    let mut defs = Vec::from_iter(g.defs().iter().flatten());
    defs.sort_by_key(|d| d.unfold_rank);
    (defs.into_iter())
        .map(|d| {
            (
                d.name.to_string(),
                g.iface_hash(g.lookup(&d.name).expect("held"))
                    .expect("held")
                    .to_hex(),
                g.body_hash(g.lookup(&d.name).expect("held"))
                    .expect("held")
                    .to_hex(),
            )
        })
        .chain((g.datas().iter().flatten()).map(|d| {
            (
                d.sorts[0].name.to_string(),
                g.data_hash(d.id).expect("held").to_hex(),
                String::new(),
            )
        }))
        .chain((g.records().iter().flatten()).map(|r| {
            (
                r.name.to_string(),
                g.record_hash(r.id).expect("held").to_hex(),
                String::new(),
            )
        }))
        .collect()
}

/// The kernel names of what a run's kernel holds on trust.
fn on_trust(fin: &Finished) -> Vec<String> {
    let report = crate::session::trust_but_for_idle_axioms(&fin.globals);
    report.on_trust.iter().map(|n| n.to_string()).collect()
}

/// Why the record of `name`'s group, which an earlier run made, was declined.
fn declined<'f>(fin: &'f Finished, name: &str) -> &'f str {
    use crate::session::{NotUsed, RecordFrom, RecordUse};
    let d = fin.report.decls.iter().find(|d| d.name == name);
    match &d.unwrap_or_else(|| panic!("no report of {name}")).record {
        RecordUse::NotInstalled {
            from: RecordFrom::CacheDirectory,
            why: NotUsed::Declined(why),
        } => why,
        other => panic!("{name}: {other:?}"),
    }
}

/// The names of the declarations a run installed.
fn reused(fin: &Finished) -> Vec<&str> {
    (fin.report.decls.iter())
        .filter(|d| d.reused)
        .map(|d| d.name.as_str())
        .collect()
}

/// A tactic's refusal in a built group has a record. It is taken while nothing that the group read has moved, and says what a run from nothing says.
#[test]
fn a_refusal_by_a_tactic_is_taken_from_its_record_while_its_reads_hold() {
    // (each line above `t` keeps its length in bytes, so that `t` stays where it is)
    let text = |f: &str, set: &str, lemma: &str, below: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev Path : N → N → Type 0\nPath a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
             abbrev f : N → N\nf n = {f:9}\n\naxiom g : N → N\n\naxiom g-is : (n : N) → Path (g n) {lemma:5}\n\nno : Path z z\nno i = z\n\n\
             ruleset R = ({set:8})\n\nt : (n : N) → Path (f (g n)) n\nt n = search R\n\nu : (n : N) → Path (f (g n)) n\nu = t\n{below}"
        )
    };
    let said = |fin: &Finished| {
        let errors = fin.report.decls.iter().map(|d| format!("{:?}", d.errors));
        (report_lines(fin), errors.collect::<Vec<_>>())
    };
    let first = text("n", "no", "n", "");
    let cold = recorded("M", &first, &[]);
    for (edited, kept, status) in [
        (first.clone(), true, Status::Rejected),
        (
            text("n", "no", "n", "\nv : N\nv = z\n"),
            true,
            Status::Rejected,
        ),
        // (a lemma that is not in the set)
        (text("n", "no", "(s n)", ""), true, Status::Rejected),
        (text("n", "no, g-is", "n", ""), false, Status::Admitted),
        (text("s n", "no", "n", ""), false, Status::Rejected),
        // (it names places in the text)
        (format!("\n{first}"), false, Status::Rejected),
    ] {
        let warm = recorded("M", &edited, &slices(&packs(&cold)));
        let t = (warm.report.decls.iter().find(|d| d.name == "t")).expect("reported");
        assert_eq!(
            (t.reused, t.status),
            (kept, status),
            "{edited}\n{:?}",
            t.record
        );
        assert_eq!(said(&warm), said(&recorded("M", &edited, &[])), "{edited}");
    }
}

/// Each definition under a header is held to what the header reads, and takes the same steps whichever of them came from a record.
#[test]
fn the_definitions_under_a_header_fare_alike_on_every_road() {
    let text = |t: &str, first: &str| {
        format!(
            "data N : Type 0 where\n  z : N\n\ndata P : N → Type 0 where\n\nabbrev T : Type 0\nT = {t}\n\nrecord R : Type 0 where\n  f : {{k : N}} → P k → N\n\n\
             mod _ (n : T) (p : P n) (r : R) (q : P (r.f p)) where\n  abbrev a : Type 1\n  a = {first}\n\n  abbrev b : Type 1\n  b = Type 0\n\n\
             mod _ (x : _) where\n  abbrev c : P x → N\n  c q = x\n\n  abbrev d : x → Type 0\n  d q = x\n"
        )
    };
    let cold = recorded("M", &text("N", "Type 0"), &[]);
    let status =
        |fin: &Finished, name| (fin.report.decls.iter().find(|d| d.name == name)).map(|d| d.status);
    assert_eq!(status(&cold, "c"), Some(Status::Admitted));
    for (edited, kept) in [
        (text("N", "N → Type 0"), "b"),
        (
            text("N", "Type 0").replace("b = Type 0", "b = N → Type 0"),
            "a",
        ),
        (text("N → N", "Type 0"), ""),
    ] {
        let warm = recorded("M", &edited, &slices(&packs(&cold)));
        let under = reused(&warm)
            .into_iter()
            .filter(|it| ["a", "b"].contains(it));
        assert_eq!(under.collect::<String>(), kept, "{edited}");
        let fresh = recorded("M", &edited, &[]);
        assert_eq!(report_lines(&warm), report_lines(&fresh), "{edited}");
        assert!(packs(&warm) == packs(&fresh), "{edited}");
    }
}

/// A dear header counts alike for each definition under it, whichever of them it was read for.
#[test]
fn a_dear_header_counts_alike_for_each_definition() {
    for numeral in ["0", "1", "2", "(p 0)"] {
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev drain : N → N → N\ndrain z m = m\ndrain (s n) m = drain n m\n\n\
             abbrev slow : N → N\nslow z = z\nslow (s n) = drain n (slow n)\n\ndata Q (a b : N) (e : Id N (slow a) z) : Type 0 where\n\n\
             mod _ (p : Path N z z) (x : Q 900 {numeral} refl) where\n  t : N\n  t = z\n\n  u : N\n  u = z\n"
        );
        let fin = recorded("M", &text, &[]);
        let [.., t, u] = &fin.report.decls[..] else {
            panic!("reported")
        };
        assert_eq!((t.status, u.status), (Status::Admitted, Status::Admitted));
        assert_eq!(t.steps, u.steps);
    }
}

/// A probe in a header is a hole for each definition, also after the probe was judged for the first.
#[test]
fn a_probe_in_a_header_is_a_hole_for_each_definition() {
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata Is : N → Type 0 where\n\n\
                mod _ (x : N) (u : Is {! 2 !}) where\n  d : N → N\n  d z = x\n  d (s n) = x\n\n  e : N\n  e = x\n";
    let fin = recorded("M", text, &[]);
    let holed = (fin.report.decls.iter()).filter(|d| d.status == Status::HasHoles);
    assert_eq!(holed.count(), 2);
}

/// A run that records reports what a run that does not reports. A second run handed the first's
/// records installs every group that was admitted and elaborates the rest again, ends with the
/// same reports and the same kernel items, and leaves the same bytes.
#[test]
fn a_module_opened_with_its_records_installs_what_was_admitted() {
    let (bare, _) = through_the_entry("M", NAT, &[], &mut NoModules);
    assert!(bare.records.is_empty());
    let cold = recorded("M", NAT, &[]);
    assert_eq!(report_lines(&cold), report_lines(&bare));
    assert_eq!(kernel_items(&cold), kernel_items(&bare));
    assert_eq!(reused(&cold), Vec::<&str>::new());
    assert_eq!(cold.records.len(), 1);
    assert_eq!(
        (
            cold.records[0].module.as_str(),
            cold.records[0].installed,
            cold.records[0].made
        ),
        ("M", 0, 3)
    );
    let first = packs(&cold);
    let warm = recorded("M", NAT, &slices(&first));
    assert_eq!(reused(&warm), ["ℕ", "add", "two"]);
    assert_eq!(report_lines(&warm), report_lines(&bare));
    assert_eq!(kernel_items(&warm), kernel_items(&bare));
    assert_eq!((warm.records[0].installed, warm.records[0].made), (3, 0));
    assert_eq!(packs(&warm), first);
}

const SUMS: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)

abbrev two : ℕ
two = add (suc zero) (suc zero)

abbrev computes : Id ℕ two (suc (suc zero))
computes = refl

abbrev apart : ℕ → ℕ
apart n = suc n
";

/// After an edit the edited group and those that read what it changed are elaborated, and no
/// other: wherever the groups now stand in the text.
#[test]
fn an_edit_costs_the_groups_that_read_it_and_a_tail_costs_itself() {
    let first = packs(&recorded("M", SUMS, &[]));
    // a tail, and a declaration and a comment put in front: every place in the text moves
    let longer = format!(
        "-- a comment\nabbrev front : Type 1\nfront = Type 0\n\n{SUMS}\nabbrev tail : ℕ\ntail = suc two\n"
    );
    let run = recorded("M", &longer, &slices(&first));
    assert_eq!(reused(&run), ["ℕ", "add", "two", "computes", "apart"]);
    assert_eq!(
        report_lines(&run),
        report_lines(&recorded("M", &longer, &[]))
    );
    // another body for `add`, with the same values: `computes` unfolded it
    let edited = SUMS.replace(
        "add (suc m) n = suc (add m n)",
        "add (suc m) n = add m (suc n)",
    );
    assert_ne!(edited, SUMS);
    let run = recorded("M", &edited, &slices(&first));
    assert!(
        run.report
            .decls
            .iter()
            .all(|d| d.status == Status::Admitted)
    );
    assert!(reused(&run).contains(&"ℕ") && reused(&run).contains(&"apart"));
    assert!(!reused(&run).contains(&"add") && !reused(&run).contains(&"computes"));
    let scratch = recorded("M", &edited, &[]);
    assert_eq!(report_lines(&run), report_lines(&scratch));
    assert_eq!(kernel_items(&run), kernel_items(&scratch));
    assert_eq!(packs(&run), packs(&scratch));
    // both runs' packs in one pool. `computes` has one key in both texts and a record in each
    // pack, which differ in what they read of `add`: the pack handed over first is the one asked
    let second = packs(&run);
    let both: Vec<&[u8]> = slices(&first).into_iter().chain(slices(&second)).collect();
    assert_eq!(reused(&recorded("M", SUMS, &both)).len(), 5);
    assert_eq!(
        reused(&recorded("M", &edited, &both)),
        ["ℕ", "add", "two", "apart"]
    );
    let both: Vec<&[u8]> = slices(&second).into_iter().chain(slices(&first)).collect();
    assert_eq!(reused(&recorded("M", &edited, &both)).len(), 5);
}

const FILE_N: &str = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev add : ℕ → ℕ → ℕ
add zero n = n
add (suc m) n = suc (add m n)
";

const FILE_B: &str = "data 𝔹 : Type 0 where
  tt : 𝔹
  ff : 𝔹

abbrev not : 𝔹 → 𝔹
not tt = ff
not ff = tt
";

/// Two texts that join the same two files, in either order, each before a file of its own: every
/// declaration has its file's name in the kernel, and the second text's run installs both files
/// from the first's records and leaves the bytes a run that elaborates them leaves.
#[test]
fn files_joined_into_two_texts_share_their_names_and_records() {
    let one = format!("{FILE_N}\n{FILE_B}\nabbrev uses : ℕ\nuses = add (suc zero) zero\n");
    let other = format!("{FILE_B}\n{FILE_N}\nabbrev flips : 𝔹\nflips = not tt\n");
    let first = in_modules(&[("𝔹", "Bool"), ("uses", "One")], || {
        recorded("Nat", &one, &[])
    });
    assert!(
        first
            .report
            .decls
            .iter()
            .all(|d| d.status == Status::Admitted)
    );
    let modules = |f: &Finished| -> Vec<(String, usize, usize)> {
        (f.records.iter())
            .map(|r| (r.module.clone(), r.installed, r.made))
            .collect()
    };
    assert_eq!(
        modules(&first),
        [
            ("Nat".to_string(), 0, 2),
            ("Bool".to_string(), 0, 2),
            ("One".to_string(), 0, 1)
        ]
    );
    for name in ["Nat.add", "Bool.not", "One.uses"] {
        assert!(first.globals.lookup(name).is_some(), "{name}");
    }
    let handed = packs(&first);
    let second = in_modules(&[("ℕ", "Nat"), ("flips", "Other")], || {
        recorded("Bool", &other, &slices(&handed))
    });
    assert_eq!(
        modules(&second),
        [
            ("Bool".to_string(), 2, 0),
            ("Nat".to_string(), 2, 0),
            ("Other".to_string(), 0, 1)
        ]
    );
    assert_eq!(reused(&second), ["𝔹", "not", "ℕ", "add"]);
    let scratch = in_modules(&[("ℕ", "Nat"), ("flips", "Other")], || {
        recorded("Bool", &other, &[])
    });
    assert_eq!(report_lines(&second), report_lines(&scratch));
    assert_eq!(kernel_items(&second), kernel_items(&scratch));
    assert_eq!(packs(&second), packs(&scratch));
    // under the text's one name nothing is shared: the names differ
    let flat = recorded("Other", &other, &slices(&handed));
    assert_eq!(reused(&flat), Vec::<&str>::new());
}

/// What `next_module` refuses, each leaving the entry as it was.
#[test]
fn a_module_is_begun_once_under_a_name_a_module_may_have() {
    let mut modules = MemoryModules(
        [(
            "Lib".to_string(),
            "abbrev thing : Type 1\nthing = Type 0\n".to_string(),
        )]
        .into_iter()
        .collect(),
    );
    let line = ImportLine {
        module: "Lib".to_string(),
        at: Span::at(0),
    };
    let mut entry = Entry::open(
        "A",
        &[line],
        &mut modules,
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
    )
    .expect("opens");
    assert!(
        entry
            .next_module("A")
            .unwrap_err()
            .contains("begun earlier")
    );
    assert!(
        entry
            .next_module("Lib")
            .unwrap_err()
            .contains("import lines loaded")
    );
    assert!(entry.next_module("not a name").is_err());
    entry.next_module("B").expect("a new name");
    assert!(
        entry
            .next_module("A")
            .unwrap_err()
            .contains("begun earlier")
    );
    assert!(
        entry
            .next_module("B")
            .unwrap_err()
            .contains("begun earlier")
    );
}

/// `open` holds the name of the module that it opens to what `next_module` holds one to: not the name of a
/// module that its import lines reach, by a line or through another module, and not a name that is,
/// or lies under, that of a type which they brought.
#[test]
fn a_module_is_not_opened_under_a_name_that_its_import_lines_bring() {
    let opened = |module: &str, line: &str| {
        let texts = [
            ("Lib", "pub data D : Type 0 where\n  d : D\n"),
            (
                "Over",
                "from Lib use D\n\nabbrev pub over : Type 0\nover = D\n",
            ),
        ];
        let mut modules =
            MemoryModules((texts.iter().map(|(n, t)| (n.to_string(), t.to_string()))).collect());
        let line = ImportLine {
            module: line.to_string(),
            at: Span::at(0),
        };
        match Entry::open(
            module,
            &[line],
            &mut modules,
            CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        ) {
            Ok(_) => "opened".to_string(),
            Err(OpenError::Name(why)) => why,
            Err(other) => panic!("{other}"),
        }
    };
    assert_eq!(opened("A", "Over"), "opened");
    assert!(opened("Lib", "Lib").contains("import lines reach"));
    assert!(opened("Lib", "Over").contains("import lines reach"));
    for under in ["Lib.D", "Lib.D.Sub"] {
        let why = opened(under, "Over");
        assert!(why.contains("`Lib.D` is a data type"), "{under}: {why}");
    }
}

/// What every key of a record begins with: the build, the options that move words, and the room of the arena.
#[test]
fn the_build_and_the_options_are_in_every_key() {
    let prefix = |opts| {
        let entry: Entry<'static> = Entry::open("M", &[], &mut NoModules, opts).expect("opens");
        String::from_utf8_lossy(entry.key_prefix()).into_owned()
    };
    let bare = prefix(CheckOptions::on(UNLIMITED));
    assert!(
        bare.starts_with(&format!("kernel={} ", crate::artifact::kernel_id())),
        "{bare}"
    );
    // the parts of a goal that a host wants are in the key, row by row
    let wanting = |place| {
        let mut options = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let of = "M.Seq".to_string();
        (options.parts_of_the_goal).push(crate::session::WantedArgument { of, place });
        prefix(options)
    };
    use crate::session::ArgumentPlace::{FromTheEnd, FromTheStart};
    let keys = [FromTheStart(0), FromTheStart(1), FromTheEnd(0)].map(wanting);
    assert!(keys[0] != keys[1] && keys[0] != keys[2] && keys[0] != bare);
    // so is whether the host wants heads
    let with_heads = CheckOptions {
        heads: Some(|_| false),
        ..CheckOptions::on(UNLIMITED)
    };
    assert_ne!(prefix(with_heads), bare);
    // the room of the session's term arena is in every key as well: what the process gives where the
    // limits name none, and else what they name. So a pack made under another arena serves nothing here
    let room = antt_terms::syntax::ArenaCapacity::for_this_process().nodes;
    assert!(bare.contains(&format!(" arena_nodes={room} ")), "{bare}");
    let small = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
        .with_arena(antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16));
    let under_less = prefix(CheckOptions::under(small));
    assert!(under_less.contains(" arena_nodes=65536 "), "{under_less}");
    // so is the room of the arena's other tables, which a host can size by hand: as many nodes and other room there is another key
    let sized = antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16);
    for by_hand in [
        antt_terms::syntax::ArenaCapacity {
            runs: sized.runs * 2,
            ..sized
        },
        antt_terms::syntax::ArenaCapacity {
            interned: sized.interned * 2,
            ..sized
        },
    ] {
        let limits =
            antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(by_hand);
        let key = prefix(CheckOptions::under(limits));
        assert_ne!(key, under_less, "{by_hand:?}");
    }
}

/// The installed items are not checked again, and the run says so three
/// ways: each declaration's report, the kernel's count, the kernel's trust report by name.
#[test]
fn installed_records_are_named_in_the_trust_report() {
    let cold = recorded("M", NAT, &[]);
    assert!(crate::session::kernel::is_clean(
        &crate::session::trust_but_for_idle_axioms(&cold.globals)
    ));
    let first = packs(&cold);
    let warm = recorded("M", NAT, &slices(&first));
    assert_eq!(reused(&warm), ["ℕ", "add", "two"]);
    let report = crate::session::trust_but_for_idle_axioms(&warm.globals);
    for name in ["M.ℕ", "M.add", "M.two"] {
        assert!(
            report.on_trust.iter().any(|n| &**n == name),
            "{name}: {report:?}"
        );
    }
    assert_eq!(warm.globals.admitted_on_trust(), report.on_trust.len());
    assert_eq!(kernel_items(&warm), kernel_items(&recorded("M", NAT, &[])));
    assert_eq!(packs(&warm), first);
}

/// A definition `n : Type 1` with the value `v`.
fn universe(n: &str, v: &str) -> String {
    format!("abbrev {n} : Type 1\n{n} = {v}\n\n")
}

/// Two definitions that change places cost the group below them that compared them, and no other.
#[test]
fn a_swap_costs_the_group_that_compared_the_two() {
    let d = universe;
    let (a, b) = (d("a", "Type 0"), d("b", "Type 0"));
    let below = format!("{}abbrev e : Id (Type 1) a b\ne = refl\n", d("c", "a"));
    let (abc, bac) = (format!("{a}{b}{below}"), format!("{b}{a}{below}"));
    let made = packs(&recorded("M", &abc, &[]));
    let again = recorded("M", &abc, &slices(&made));
    assert_eq!(reused(&again), ["a", "b", "c", "e"]);
    let installed = packs(&again);
    let scratch = recorded("M", &bac, &[]);
    for bytes in [&made, &installed] {
        let run = recorded("M", &bac, &slices(bytes));
        assert_eq!(reused(&run), ["b", "a", "c"]);
