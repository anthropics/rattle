// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The glob, `use a.b.*` (docs/packaging.md §1.1): every name that the file may see of a module below its own.
//!
//! A glob makes the rows that a list of leaves would make, one for each row of the other module's table. What sets it apart is that it yields. A spelling that
//! the file names itself, by a declaration, a leaf that names it or a `mod` line, is not taken from a glob, whichever of the two is written first. So the globs
//! of a header are kept aside while its lines are read ([`Scoper::use_decl`]) and are read when the header has ended ([`Scoper::read_the_globs`]).

use super::*;

/// A glob of the header, as [`Scoper::use_decl`] keeps it.
pub(super) struct Glob {
    /// the longest beginning of its path that the loader made available, and where that stands
    pub(super) module: String,
    pub(super) module_at: Span,
    /// what stands between that module and the `.*`: names of rows that denote modules
    pub(super) rest: Option<String>,
    /// where the leaf's own part stands: a refusal of what the glob brings is reported there
    pub(super) at: Span,
    /// its line is marked `pub`, `unfoldable`
    pub(super) public: bool,
    pub(super) unfoldable: bool,
    /// by which a message states its path
    pub(super) mounts: antt_text::show::Mounts,
}

impl Glob {
    /// The path before the `.*`, for the words of a message: the module, and what stands behind it.
    fn spelled(&self) -> String {
        match &self.rest {
            Some(rest) => format!("{}.{rest}", self.module),
            None => self.module.clone(),
        }
    }

    /// That path as a message states it.
    fn path(&self) -> String {
        crate::names::shown(&self.mounts.written(&self.spelled())).into_owned()
    }
}

/// What a glob that was read to its end has brought into the file, for an editor: the resolution table has a row for each name that is written, and a glob
/// writes none.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GlobRead {
    /// where the glob's leaf stands: the occurrence of its own row of the resolution table
    pub at: Span,
    /// in the order in which it brought them
    pub brought: Vec<Brought>,
    /// the rows that it did not bring, since a leaf of the file names the very thing under that spelling: its marks have joined the leaf's, on the one row that
    /// the two lines make. (What else covers a glob's row is in neither list)
    pub joined: Vec<Brought>,
}

/// A row of another module's table that a glob or the header has brought, or whose like in this file a glob has joined. Its `site`, `kind` and `item` are those of the row that
/// the resolution table has for a leaf which names the same thing ([`Resolution`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Brought {
    pub spelling: String,
    pub site: Site,
    pub kind: ResKind,
    pub item: Option<GlobalId>,
    /// what the glob gives this file's row of the right to unfold ([`Import::unfold`]): its own part, whatever another line gives. A module's row has no such mark
    pub unfold: bool,
}

impl Brought {
    fn new(spelling: &str, to: impl Into<LeadsTo>, kind: ResKind, unfold: bool) -> Brought {
        let LeadsTo { site, item } = to.into();
        Brought {
            spelling: spelling.to_string(),
            site,
            kind,
            item,
            unfold,
        }
    }

    /// A row that denotes a module, which leads to the module's file as a whole.
    fn module(row: &ModuleRow) -> Brought {
        let top = Site {
            file: row.table.file,
            span: Span::new(0, 0),
        };
        Brought::new(row.spelling.characters(), top, ResKind::Module, false)
    }
}

/// The spellings that a file names itself, which no glob brings ([`Scoper::named_here`]). An item and a module may share a spelling,
/// so a leaf that names the one does not cover the other.
struct Named {
    /// what the file declares, and the items that its leaves bring, by their spellings
    items: TextSet<String>,
    /// the file's child modules, which cover an item of their characters too
    children: TextSet<Unmarked<'static>>,
    /// what covers a module: what the file declares, its child modules, and the modules that its leaves bring
    modules: TextSet<Unmarked<'static>>,
    /// the modules that the file's leaves bring, by their whole names. A module has one name in a file: the one that a leaf gives it
    brought: TextSet<String>,
}

/// For each spelling that a glob has brought, the path of the first glob that brought it: for the refusal of a second that brings something else.
#[derive(Default)]
struct CameBy {
    items: TextMap<String, String>,
    modules: TextMap<String, String>,
}

/// The module that `row` denotes, with the levels at which it takes it.
fn view_of(row: &ModuleRow) -> String {
    format!(
        "{} {}",
        row.table.module,
        row.table.taken_at.text(&|row| row.to_string())
    )
}

impl<'a, 't> Scoper<'a, 't> {
    /// A name that a refused leaf asks for, and no other leaf brings, is not to be read as the module that a glob has brought under it. The row stays, since the loader reads it off the header.
    fn shut_what_refused_leaves_ask_for(&mut self) {
        let brought = self.globs_read.iter().flat_map(|glob| &glob.brought);
        let modules = brought.filter(|row| row.kind == ResKind::Module);
        let modules = TextSet::from_iter(modules.map(|row| &*row.spelling));
        let header = self.frames.lines_mut(HEADER);
        for (_, asked, _) in &self.refused_leaves {
            let name = Unmarked::of(asked);
            if modules.contains(name.characters()) && !header.imports.asked().any(|it| it == asked)
            {
                header.qualifiers.remove(&name);
                header.through_rows.retain(|it| it.0 != name);
            }
        }
    }

    /// The header has ended: its globs are read, in written order. `decls` are the file's declarations. The order decides nothing. What the file names covers what
    /// any glob brings, two globs that bring one thing make one row, and two that bring different things under one spelling are refused.
    pub(super) fn read_the_globs(&mut self, decls: &[DeclId]) -> SResult<()> {
        if self.globs.is_empty() {
            return Ok(());
        }
        let named = self.named_here(decls);
        let mut came_by = CameBy::default();
        for glob in std::mem::take(&mut self.globs) {
            self.globs_read.push(GlobRead {
                at: glob.at,
                brought: Vec::new(),
                joined: Vec::new(),
            });
            // (an editor is told nothing of a glob that is refused, nor of those behind it, which are not read)
            self.read_a_glob(&glob, &named, &mut came_by)
                .inspect_err(|_| _ = self.globs_read.pop())?;
        }
        self.shut_what_refused_leaves_ask_for();
        Ok(())
    }

    /// What each glob of the header that was read to its end has brought, in written order; the list is empty afterward.
    pub fn globs_read(&mut self) -> Vec<GlobRead> {
        std::mem::take(&mut self.globs_read)
    }

    /// For an editor, each as a text writes it: the names that the header and the prelude bring, the names that stand for modules, and the names in each
    /// such module's table, as `M.x`.
    pub(crate) fn names_of_the_header(&self) -> Vec<Brought> {
        use crate::names::shown;
        let item = |name: &str, g| {
            let (site, kind) = (
                self.globals.for_the_editor(g),
                self.res_kind_for_the_editor(g),
            );
            Brought::new(name, site, kind, false)
        };
        let module = |name: &str, table: &ModuleExports| {
            let (file, span) = (table.file, Span::new(0, 0));
            Brought::new(name, Site { file, span }, ResKind::Module, false)
        };
        let holds = |at, name| (self.frames.means(name)).is_some_and(|it| it.own || it.at == at);
        let lines = Vec::from_iter(self.frames.outward()).into_iter().rev();
        let names = lines.flat_map(|(at, f)| {
            let names = f.lines.imports.spellings().filter(move |it| holds(at, it));
            names.map(move |name| (name, f.lines.imports.denotes(name)))
        });
        let items = (names.filter(|it| !self.the_host_refuses(it.0))).flat_map(|(name, meant)| {
            let meant = match meant {
                Some(Visible::Global(g)) => std::slice::from_ref(g),
                Some(Visible::Cons(all) | Visible::Ambiguous(all)) => all,
                _ => &[],
            };
            meant.iter().map(move |g| item(&shown(name), *g))
        });
        let mut all = Vec::from_iter(items);
        self.asked.for_what_only_a_refusal_tells(|| {
            for (name, table) in self.frames.qualifiers() {
                let (name, rows) = (shown(name), self.asked.all_of(table));
                let behind = |last: &str| format!("{name}.{}", shown(last));
                all.push(module(&name, table));
                all.extend((rows.names().iter()).map(|i| item(&behind(&i.spelling), i.global)));
                let modules = rows.modules().iter();
                all.extend(modules.map(|m| module(&behind(m.spelling.characters()), &m.table)));
            }
        });
        all
    }

    /// The glob that is being read brings `row`.
    fn has_brought(&mut self, row: Brought) {
        let glob = self.globs_read.last_mut().expect("a glob is being read");
        glob.brought.push(row);
    }

    /// The marks of the glob that is being read have joined those of this file's row for `row`, which a leaf made.
    fn has_joined(&mut self, row: Brought) {
        let glob = self.globs_read.last_mut().expect("a glob is being read");
        glob.joined.push(row);
    }

    /// What the file names itself, now that every other line of the header has been read: what it declares, further down too, its child modules, and what its
    /// leaves name. Not what an `open` line brings, which is no name of the module and hides a glob's name as it hides a leaf's. (A child covers an item as well: the loader takes the longest beginning of a path that
    /// is a module, so no path from outside would reach the item's row.)
    fn named_here(&self, decls: &[DeclId]) -> Named {
        let mut declared = self.declared_anywhere(decls);
        let line = self.whole.module_line().and_then(|it| match it {
            cst::Decl::Module { body, .. } => Some(&body.items[..]),
            _ => None,
        });
        let late = self.opened_by(line.unwrap_or(decls)).into_sorted();
        let public = |it: &(_, layers::Takes)| matches!(it.1, layers::Takes::Line(true, _));
        declared.extend(late.filter(|it| it.1.iter().any(public)).map(|it| it.0));
        let children: TextSet<Unmarked<'static>> = (self.declared_children().map(|c| c.kept()))
            .chain(self.given_children.iter().cloned())
            .collect();
        let items = (declared.iter().map(|name| name.to_string()))
            .chain(self.header().used.iter().map(|row| row.spelling.clone()))
            .chain(self.refused_leaves.iter().map(|leaf| leaf.1.clone()))
            .collect();
        // (a declaration covers a module of its name: [`takes_the_name`])
        let blocks = self.frames[FILE].blocks.sorted().map(|it| *it.0);
        let modules = (declared.iter().copied().chain(blocks))
            .map(|name| Unmarked::of(name).kept())
            .chain(children.sorted().cloned())
            .chain(
                self.header()
                    .used_modules
                    .iter()
                    .map(|row| row.spelling.clone()),
            )
            .collect();
        let brought = self.header().used_modules.iter().map(view_of).collect();
        Named {
            items,
            children,
            modules,
            brought,
        }
    }

    /// One glob: its module is found and held to stand below the file's own, and each row of its table makes a row here unless `named` has the spelling.
    fn read_a_glob(&mut self, glob: &Glob, named: &Named, came_by: &mut CameBy) -> SResult<()> {
        // (a glob stands in a module that has a child, of which no leaf is called unused: [`Self::unused_leaves`])
        self.leaves.push(HeaderLeaf {
            at: glob.at,
            name: String::new(),
            module: String::new(),
            items: Vec::new(),
            brought: None,
            counts: true,
            unfolds: false,
            through: None,
        });
        // the module that the path begins with is had, or not, as for a leaf that takes nothing from it
        self.import_line(&ImportWords {
            module: ModuleWord::of(ImportWord::given(&glob.module, glob.module_at)),
            settled: 0,
            qualifier: None,
            using: Vec::new(),
            public: glob.public,
            unfoldable: glob.unfoldable,
            form: None,
            written: None,
            applied: Vec::new(),
        })?;
        let table = self.table_of_a_glob(&glob.module, glob.rest.as_deref(), Some(glob.at));
        let table = table
            .or_else(|why| self.err(glob.at, format!("the glob of `{}`: {why}", glob.path())))?;
        let here = self.module_name.as_deref();
        if !here.is_some_and(|here| {
            table.module != here && ModuleExports::seen_whole_from(here, &table.module)
        }) {
            let not_below = match here {
                Some(here) => format!(
                    "`{}` does not stand below `{}`",
                    crate::names::written(&self.mounts.written(&table.module)),
                    crate::names::written(&self.mounts.written(here))
                ),
                None => "this text is no module, so none stands below it".to_string(),
            };
            return self.err(
                glob.at,
                crate::m![
                    format!(
                        "the glob of `{path}` is refused: `*` brings every name of a module below the file's own, and {not_below}. Name what is wanted, `from {line} use …`, or bring the module in, `",
                        path = glob.path(),
                        line = self.on_a_line(&glob.spelled()),
                    ),
                    crate::message::Import::module(&table.module).by_the_path(&glob.spelled()),
                    "`"
                ],
            );
        }
        // (for an editor the leaf's whole token, `a.b.*`, is the module's)
        let top = Site {
            file: table.file,
            span: Span::new(0, 0),
        };
        self.record(glob.at, top, ResKind::Module);
        // (from here on all that this view of the table says counts: the file's checked file is held to the whole of it)
        let rows = self.asked.globs(&table);
        let (names, modules) = (rows.names(), rows.modules_of_a_glob());
        let names = names.chunk_by(|a, b| a.spelling == b.spelling);
        for same in names.filter(|same| !is_made(&same[0])) {
            let spelling = &same[0].spelling;
            _ = self.some_given_child(|child| takes_the_name(spelling, child));
            // (a child covers an item of its name: [`takes_the_name`])
            match named.items.contains(spelling) || named.children.contains(&Unmarked::of(spelling))
            {
                true => self.joins_the_named_item(glob, &table, same),
                false => self.brings_an_item(glob, &table, same, &mut came_by.items)?,
            }
        }
        for row in modules {
            // (the loader goes by headers, which do not show that a leaf brings a block)
