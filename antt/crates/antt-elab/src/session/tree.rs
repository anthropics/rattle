// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tree of modules (docs/packaging.md §1): which beginning of a `use` path is a module, and
//! who may name it.
//!
//! A module exists because its parent's header says `mod B` or `pub mod B`; a library's root module is named as the
//! library. So the tree is read off headers, with nothing checked, and what a file needs is read off its own
//! header and the tree: of each path, the longest beginning that is a module (as a rule less the last name, if that is to be an item's). The rest of the path is looked up in
//! that module's table by the scope checker.

pub(crate) mod afar;

use super::below::lines_not_pub;
use super::entry::LeafForm;
use super::{ModuleText, Resolve, is_builtin_module};
use crate::artifact::AskedOutside;
use crate::carried::shelf::UNREAD;
use crate::cst::Cst;
use crate::hash::Map;
use crate::message::{OwnScope, PathCame, WhyNot};
use crate::scope::ModuleExports;
use crate::span::Span;
use crate::token::Tokens;
use antt_text::{atoms, show::first_name};
use std::borrow::Cow;

/// One leaf of a `use` line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct UsePath {
    /// the whole path as written: the paths of the groups around the leaf and its own, joined by dots
    pub whole: String,
    /// how many bytes of `whole` the groups' paths take, the dots between them included (0: no group)
    pub groups: usize,
    /// marked `syntax`: what stands around it is then the module
    pub syntax: bool,
    /// its line is marked `pub`, `unfoldable`
    pub public: bool,
    pub unfoldable: bool,
    /// for each beginning of `whole`, by its number of segments less one, where it ends
    /// ([`crate::cst::UseLeaf::place_of`])
    pub places: Vec<Span>,
    /// the name that the leaf brings: its `as` name, or else the path's last segment. If the whole path is a module, that is the
    /// module's qualifier. (Of a dotted name of the text, [`UsePath::read_as_a_path`]: empty. So too of a glob, which brings no one name.)
    pub local: String,
    /// the text has `package.` before it, which is left out of `whole`: it begins at the libraries. Nothing that the header brings hides its first segment, and that segment is
    /// no module of the file's own library
    pub rooted: bool,
    /// it is a leaf of a `use` line that stands in a text: not a line that is given as data, and not a dotted name of a term
    pub leaf_of_a_text: bool,
    /// It is stated for the terms of a module that is filled ([`crate::plugin::BuiltModule::reads`]): it makes an edge, and brings no name. Its first name is a library's, `rooted`
    /// or not: it is not read in the module's own scope
    pub for_a_term: bool,
    /// It is a dotted name of a declaration ([`UsePath::read_as_a_path`]). Its last name is an item's, whatever the tree has so spelled: a module cannot stand where an item is wanted. So the
    /// module that it leads to is sought among the names before the last. (Not below `Prim`, where a name that is all a native extension's module is told of the extension.)
    pub ends_in_an_item: bool,
    /// what its last name is to be, if it says so. (Of a glob: the name before the `.*`.) An item's name is no step behind a row ([`Tree::find`])
    pub form: Option<LeafForm>,
    /// the name that it brings may pass levels ([`Cst::leaves_that_may_pass`])
    pub may_pass: bool,
    /// the named block in which its line stands ([`Cst::blocks_of_the_header`])
    pub block: Option<String>,
}

/// What antt asked of `mounts` to write the whole name `whole`. A checked file that keeps it goes when that path moves.
pub(crate) fn asked_to_write(
    mounts: &antt_text::show::Mounts,
    whole: &str,
) -> Option<AskedOutside> {
    (!mounts.is_empty()).then(|| AskedOutside::Written(whole.into(), mounts.written(whole).into()))
}

/// What the graph knows an edge by. (A large check holds millions of these, so copies of one share its names.)
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Link(std::sync::Arc<Linked>);

impl std::ops::Deref for Link {
    type Target = Linked;
    fn deref(&self) -> &Linked {
        &self.0
    }
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct Linked {
    /// a path that the file may write, from a library on
    pub written: String,
    /// The module to which it leads, if it goes through rows. (And of a part's import, which nobody wrote.)
    pub behind: Option<String>,
}

impl Link {
    pub(crate) fn new(written: String, behind: Option<String>) -> Link {
        Link(Linked { written, behind }.into())
    }

    pub(crate) fn written(module: &str) -> Link {
        Link::new(module.to_string(), None)
    }

    /// The whole name of the module to which it leads, or was to lead.
    pub(crate) fn module(&self) -> &String {
        self.behind.as_ref().unwrap_or(&self.written)
    }

    /// Equal for the copies of one link; while it lives, no other link has it.
    pub(crate) fn address(&self) -> usize {
        std::sync::Arc::as_ptr(&self.0) as usize
    }

    pub(crate) fn lent(&self) -> (&str, &str) {
        (&self.written, self.module())
    }

    /// The path and the module of a word of a checked file's `imports-written` line, as `Display` writes it.
    pub(crate) fn read(word: &str) -> (&str, &str) {
        word.split_once("..").unwrap_or((word, word))
    }
}

/// The path, and behind two dots the module if that is another: no name is empty.
impl std::fmt::Display for Link {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.behind {
            Some(module) => write!(f, "{}..{module}", self.written),
            None => f.write_str(&self.written),
        }
    }
}

impl UsePath {
    /// A dotted name of the text `src` that the scope checker read as a path (`crate::scope::Asked::paths`). A term may name an item by the whole
    /// path of its module, with no `use` line, or by a path that goes down from a module's qualifier to a module below it:
    /// so such a name may begin with a module that the file needs ([`Tree::find_mentioned`]). `None`: it has no dot.
    pub(crate) fn read_as_a_path(src: &str, read: &crate::scope::PathRead) -> Option<UsePath> {
        let count = read.names.split('.').count();
        // (Where each beginning of it ends. A name that a plug-in made stands nowhere in the text as it is spelled: then the place that it
        // was read at stands for each.)
        let names: Vec<_> = match read.at.holds_in(src) {
            true => (crate::token::segments(src, read.at))
                .skip(read.rooted as usize)
                .collect(),
            false => Vec::new(),
        };
        let as_written =
            names.len() == count && (names.iter().map(|n| &*n.text)).eq(read.names.split('.'));
        (count > 1).then(|| UsePath {
            may_pass: false,
            block: None,
            whole: atoms::canonical(&read.names).into_owned(),
            groups: 0,
            syntax: false,
            public: false,
            unfoldable: false,
            places: match as_written {
                true => (names.iter().map(|n| names[0].span.join(n.span))).collect(),
                false => vec![read.at; count],
            },
            local: String::new(),
            rooted: read.rooted,
            leaf_of_a_text: false,
            for_a_term: false,
            ends_in_an_item: true,
            form: Some(LeafForm::Item),
        })
    }

    /// [`UsePath::read_as_a_path`] of each of `read`, each spelling once.
    pub(crate) fn all_read_as_paths(src: &str, read: &[crate::scope::PathRead]) -> Vec<UsePath> {
        let mut seen: crate::hash::TextSet<(bool, &str)> = Default::default();
        (read.iter())
            .filter(|path| seen.insert((path.rooted, path.names.as_str())))
            .filter_map(|path| UsePath::read_as_a_path(src, path))
            .collect()
    }

    /// How the path came to antt.
    fn came(&self) -> PathCame {
        match (self.rooted, self.leaf_of_a_text || self.local.is_empty()) {
            (true, true) => PathCame::BehindPackage,
            (true, false) => PathCame::AsData,
            (false, _) => PathCame::Plain,
        }
    }

    fn place_of(&self, name: usize) -> Span {
        (self.places.get(name).or(self.places.last()).copied()).unwrap_or_default()
    }

    /// What the walk found for this path.
    fn found(&self, written: String, module: Result<String, WhyNot>, public: bool) -> Found {
        let last = written.split('.').count() - 1;
        Found {
            at: self.place_of(last),
            names: last + 1,
            all: module.is_ok() && written == self.whole,
            written,
            module,
            public,
            behind_a_row: false,
            holders: Vec::new(),
            from_below: Vec::new(),
            denotes: None,
            unseen: false,
            ends_in: None,
        }
    }
}

/// A child of a module, as its parent declares it: what a `mod` line says.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Child {
    /// its name under the parent: the last segment of the child's own name
    pub name: String,
    /// the line is marked `pub`: whoever can name the parent can name the child. Else only the parent can, and the modules
    /// below the parent
    pub public: bool,
}

impl Child {
    /// A child with these fields. Unlike a struct literal, this call goes on compiling when `Child` gains a field.
    pub fn new(name: impl Into<String>, public: bool) -> Child {
        Child {
            name: name.into(),
            public,
        }
    }

    /// The children of the module `parent` in the tree that holds the modules `modules`, each given by its whole name, and a
    /// node above each of them, with every child `pub`: for whoever holds a plain list of modules that are open to all.
    pub fn among<'m>(modules: impl IntoIterator<Item = &'m str>, parent: &str) -> Vec<Child> {
        let below = |module: &'m str| module.strip_prefix(parent)?.strip_prefix('.');
        let mut names: Vec<&str> = (modules.into_iter().filter_map(below))
            .map(|rest| rest.split('.').next().unwrap_or(rest))
            .collect();
        names.sort_unstable();
        names.dedup();
        let child = |name: &str| Child {
            name: name.to_string(),
            public: true,
        };
        names.into_iter().map(child).collect()
    }
}

impl OwnScope {
    /// Of the parsed text: its children, what the leaves of its header bring, as the loader itself has that ([`Header::bringing`]), and what it declares. `given`: what the scope has
    /// that the text does not show, as far as the caller knows it: the module's children that are given and not declared by `mod` lines, and what its globs bring.
    pub(crate) fn of_a_text(src: &str, toks: &Tokens, cst: &Cst, given: &[String]) -> OwnScope {
        let header = Header::of_cst(src, toks, cst);
        let declared = cst.declares().into_iter().map(|name| toks.text(src, name));
        OwnScope::of(
            (header.mods.iter().map(|child| child.name.clone()))
                .chain(given.iter().cloned())
                .chain(
                    (header.bringing(|_| true).into_sorted())
                        .filter(|it| it.0.0.is_none())
                        .map(|it| it.0.1.to_string()),
                )
                .chain(declared.map(str::to_string)),
        )
    }
}

/// What a file's header says.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Header {
    pub paths: Vec<UsePath>,
    /// the `mod` lines
    pub mods: Vec<Child>,
    /// the text holds nothing else: it declares nothing
    pub alone: bool,
    /// it was read off a text, and is not made of lines that are given as data. Only a text's own paths are read in the module's scope
    pub of_a_text: bool,
}

impl Header {
    /// The header of a module that is filled: its `use` lines, and then the leaves that are stated for its terms.
    fn of_what_is_stated(stated: &crate::plugin::Stated) -> Header {
        use super::entry::GuestBrings;
        let for_a_term = |whole: String, module: usize, syntax: bool, rooted: bool| UsePath {
            may_pass: false,
            block: None,
            whole,
            groups: module,
            syntax,
            public: false,
            unfoldable: false,
            places: Vec::new(),
            // (it brings no name: [`Header::bringing`])
            local: String::new(),
            rooted,
            leaf_of_a_text: false,
            for_a_term: true,
            ends_in_an_item: false,
            form: Some(LeafForm::Item),
        };
        let reads = stated.reads.iter().map(|leaf| {
            let names: Vec<_> = leaf.path.iter().map(|n| n.canonical()).collect();
            let path = names.join(".");
            match &leaf.brings {
                GuestBrings::Syntax { name, .. } => {
                    for_a_term(format!("{path}.{name}"), path.len(), true, leaf.rooted)
                }
                GuestBrings::Module { .. } => UsePath {
                    form: Some(LeafForm::Module),
                    ..for_a_term(path, 0, false, leaf.rooted)
                },
                _ => for_a_term(path, 0, false, leaf.rooted),
            }
        });
        let mut header = Header::of_lines(&stated.uses);
        header.paths.extend(reads);
        header
    }

    /// The header that has the leaves `uses` and nothing else.
    fn of_lines(uses: &[super::entry::UseLine]) -> Header {
        let path = |u: &super::entry::UseLine| UsePath {
            // (a path that is given as a string may have the marks of an escape)
            whole: atoms::canonical(&u.path).into_owned(),
            groups: 0,
            syntax: false,
            public: u.public,
            unfoldable: u.unfoldable,
            places: vec![u.at; u.path.split('.').count()],
            local: match &u.rename {
                Some(rename) => rename.canonical().to_string(),
                None => atoms::canonical(u.path.rsplit('.').next().expect("a path has a segment"))
                    .into_owned(),
            },
            // (what is handed over as data meets no scope)
            rooted: true,
            leaf_of_a_text: false,
            for_a_term: false,
            ends_in_an_item: false,
            form: u.form,
            block: None,
            may_pass: u.applied.as_ref().is_some_and(|(names, it)| {
                let item = usize::from(u.form == Some(LeafForm::Item));
                let behind = u.path.split('.').count().saturating_sub(*names);
                !it.is_empty() && (!it.is_same() || behind > item)
            }),
        };
        Header {
            paths: uses.iter().map(path).collect(),
            ..Header::default()
        }
    }

    /// The header that has those of a host's leaves which bring items. Their paths meet no scope.
    pub(crate) fn of_items_among(leaves: &[super::entry::GuestUse]) -> Header {
        let path = |leaf: &super::entry::GuestUse| {
            let super::entry::GuestBrings::Item { rename } = &leaf.brings else {
                return None;
            };
            let plain = |name: &crate::names::Name| atoms::plain(name.canonical()).into_owned();
            Some(UsePath {
                may_pass: false,
                block: None,
                whole: Vec::from_iter(leaf.path.iter().map(plain)).join("."),
                groups: 0,
                syntax: false,
                public: false,
                unfoldable: false,
                places: leaf.places.clone(),
                local: plain(rename.as_ref().or(leaf.path.last())?),
                rooted: true,
                leaf_of_a_text: !leaf.places.is_empty(),
                for_a_term: false,
                ends_in_an_item: false,
                form: Some(LeafForm::Item),
            })
        };
        Header {
            paths: leaves.iter().filter_map(path).collect(),
            ..Header::default()
        }
    }

    /// The leaves that bring a name, by their block and that name, each by its place in `paths`. Not a leaf marked `syntax`, which brings no name. Nor a glob: the header does not show what it brings. Only names for which `such` holds.
    fn bringing(&self, such: impl Fn(&str) -> bool) -> Map<(Option<&str>, &str), Vec<usize>> {
        let mut bringing: Map<_, Vec<usize>> = Map::default();
        for (k, path) in self.paths.iter().enumerate() {
            if !path.syntax && !path.local.is_empty() && such(&path.local) {
                let key = (path.block.as_deref(), path.local.as_str());
                bringing.entry(key).or_default().push(k);
            }
        }
        bringing
    }

    /// From the parsed text.
    pub(crate) fn of_cst(src: &str, toks: &Tokens, cst: &Cst) -> Header {
        Header::with_the_leaves(src, toks, cst, &cst.uses())
    }

    /// [`Header::of_cst`], with these leaves for its `use` lines'.
    pub(crate) fn with_the_leaves(
        src: &str,
        toks: &Tokens,
        cst: &Cst,
        leaves: &[crate::cst::UseLeaf],
    ) -> Header {
        let may_pass = cst.leaves_that_may_pass(src, toks);
        // (and the lines of the blocks below the header, but for those that begin at such a block)
        let blocks = cst.blocks_of_the_header();
        let names = crate::hash::TextSet::from_iter(blocks.iter().map(|it| toks.text(src, it.0)));
        let inside = blocks.iter().flat_map(|(name, lines)| {
            let leaves = lines.iter().flat_map(|it| it.2.leaves(false, false));
            leaves.map(|leaf| (leaf, Some(toks.text(src, *name).to_string())))
        });
        let inside = inside.filter(|(it, _)| {
            it.rooted(src, toks)
                || !names.contains(antt_text::show::first_name(&it.whole(src, toks)))
        });
        let paths: Vec<UsePath> = (leaves.iter().map(|leaf| (leaf.clone(), None)).chain(inside))
            .map(|(leaf, block)| {
                let whole = leaf.whole(src, toks);
                let own = toks.text(src, leaf.path).len();
                UsePath {
                    groups: (whole.len() - own).saturating_sub(1),
                    whole,
                    syntax: leaf.syntax,
                    public: leaf.public,
                    unfoldable: leaf.unfoldable,
                    places: leaf.places(src, toks),
                    local: match leaf.glob(src, toks) {
                        true => String::new(),
                        false => (toks.text(src, leaf.local()).rsplit('.').next())
                            .expect("a path has a segment")
                            .to_string(),
                    },
                    rooted: leaf.rooted(src, toks),
                    leaf_of_a_text: true,
                    for_a_term: false,
                    ends_in_an_item: false,
                    form: Some(match leaf.groups.is_empty() || leaf.glob(src, toks) {
                        true => LeafForm::Module,
                        false => LeafForm::Item,
                    }),
                    may_pass: may_pass.binary_search(&leaf.path).is_ok(),
                    block,
                }
            })
            .collect();
        let mods = (cst.mods().into_iter())
            .map(|(name, public)| Child {
                name: toks.text(src, name).to_string(),
                public,
            })
            .collect();
        let alone = (cst.file.iter()).all(|d| {
            let mut d = *d;
            while let crate::cst::Decl::Marked { inner, .. } = cst.decl(d) {
                d = *inner;
            }
            match cst.decl(d) {
                line if line.is_of_the_header() || cst.is_scanned(d) => true,
                crate::cst::Decl::Module { body, .. } => {
                    cst.module_line().is_some() && body.items.iter().all(|d| cst.is_scanned(*d))
                }
                _ => false,
            }
        });
        Header {
            paths,
            mods,
            alone,
            of_a_text: true,
        }
    }

    /// From the text's header alone, read by the lexer and the parser that read the whole text: what
    /// [`Header::of_cst`] gives for a text that parses, since the parser takes a `use` or a `mod` only there. `Err`: the header
    /// itself cannot be read, or there was no stack left to read it with.
    pub(crate) fn scanned(src: &str, stack: antt_terms::StackBudget) -> Result<Header, Unread> {
        let said = |e: crate::error::SyntaxError| match e.kind {
            crate::error::SyntaxErrorKind::ResourceLimit => Unread::NoStack,
            _ => Unread::Said(e.render(src)),
        };
        // (no use of imported syntax stands in a header, so no plug-in is asked anything)
        let guests = crate::token::Guests::none_on(stack);
        let toks = crate::token::lex_header(src, guests).map_err(said)?;
        let toks = crate::layout::layout(src, toks).map_err(said)?;
        let cst = crate::parse::parse(src, &toks, stack).map_err(said)?;
        // (the header's tokens end where the text does only if nothing but the header is there)
        let to_the_end = toks
            .toks
            .last()
            .is_some_and(|eof| eof.span.start as usize == src.len());
        Ok(Header {
            alone: to_the_end,
            ..Header::of_cst(src, &toks, &cst)
        })
    }
}

/// Why a header was not read ([`Header::scanned`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Unread {
    /// the text's own fault, in the words that a check of it would print
    Said(String),
    /// the reader ran out of stack, because the caller stood deep in a chain of modules, which says nothing of the text
    NoStack,
}

/// [`Unread::NoStack`].
#[derive(Debug)]
pub(crate) struct NoStack;

/// The beginning of a path that is a module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Found {
    /// What the file's edge and the scope checker know the module by: the beginning as it is written, which starts at a library. Where the path's first name is read in the
    /// writer's own scope, what it stands for there is put in its place: `kid.a` in `c.M` is `c.M.kid.a` ([`Nearer`]). So one key never means two
    /// modules. Where no beginning is a module, the beginning at which the walk failed
    pub written: String,
    /// how many names of the path as it is written that beginning takes. (One, where it ends inside what the first name stands for.)
    pub names: usize,
    /// the beginning is all of the path: the leaf brings the module itself
    pub all: bool,
    /// where `written` ends in the text ([`UsePath::places`]): where the scope checker reports the module
    pub at: Span,
    /// the module's name, or why the path names none that the file may name
    pub module: Result<String, WhyNot>,
    /// whether everybody who can name the module's parent can name the module: its `mod` line is marked `pub`. So it
    /// is for a module that has no such line: a library's root, a built-in module. `pub use` passes on no other
    pub public: bool,
    /// The beginning goes through a row that denotes a module, and down from there by a `mod` line: `lib.m.PP.B` is `lib.p.B`, where `lib.m` says `pub use lib.p as PP`. The file may be
    /// unable to write the module's own name: its library need not declare `lib`, and a module above `lib.p` may be private
    pub behind_a_row: bool,
    /// the modules that have those rows, each with the mark of its `mod` line; and where the path is told to lead ([`Tree::is_told`])
    pub holders: Vec<(Link, bool)>,
    /// the modules that rows denote and that the file stands below, so that it sees more of them than the rows show
    pub from_below: Vec<String>,
    /// the module that the last row denotes, if the path ends at a row and that was asked ([`Tree::rows_of`]). Of a glob: the module before the `.*`
    pub denotes: Option<String>,
    /// the path goes on behind a part, which shows no rows: where it ends cannot be seen
    pub unseen: bool,
    /// the last module that has no child of the path's next name, which may be a named block's
    pub ends_in: Option<String>,
}

impl Found {
    /// The paths of its edges, each with the mark of the module's `mod` line, and with what makes the edge: its link, and why it fails if it does.
    pub(crate) fn links(
        &self,
    ) -> impl Iterator<Item = (&String, bool, impl FnOnce() -> (Link, Result<(), WhyNot>))> {
        let behind = self.module.as_ref().ok().filter(|_| self.behind_a_row);
        let holders = (self.holders.iter())
            .map(|(link, public)| (&link.written, link.behind.as_ref(), None, *public));
        let it = (
            &self.written,
            behind,
            self.module.as_ref().err(),
            self.public,
        );
        let above = (self.from_below.iter()).map(|module| (module, None, None, true));
        (holders.chain([it]).chain(above)).map(|(written, behind, why, public)| {
            (written, public, move || {
                let link = Link::new(written.clone(), behind.cloned());
                (link, why.cloned().map_or(Ok(()), Err))
            })
        })
    }
}

/// The rows of a module that denote modules, as its header shows them: by the row's name, the module, and whether the row is `pub`.
/// `None` for the module: it is [`Found::unseen`].
type Rows = std::sync::Arc<Map<String, (Option<String>, bool)>>;

/// What the first name of a `use` path stands for, where it is read in the scope of the module that writes the path.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Nearer {
    /// A path from a library's name on: the whole name of a child of the module, or the path of the leaf that brings the name, with that leaf's own first name read in the same
    /// way. So `use Q.{x}` beside `use c.M as Q` is read as `use c.M.{x}` is.
    pub path: String,
    /// where `path` is a module, and another leaf brings an item under the same name: the item's path
    pub item: Option<String>,
    /// `path` is a module's
    pub a_module: bool,
    /// the name is also that of a library which the module may name, and which is covered here: a refusal of the path says so
    pub covers_a_library: bool,
}

/// For each leaf of a header whose first name is read in the module's own scope, by the place of the leaf's own part of the path (the last of [`UsePath::places`]): what that name
/// stands for. It goes by the leaf and not by the spelling: in `use c.M as c` the first name is the library's, and in a line `use c.{x}` beside it the first name is that alias.
/// And, by its place, for each dotted name of the text whose first name is read so and is a library's too ([`Tree::find_mentioned`]), for the words of a refusal.
pub(crate) type Heads = Map<Span, Nearer>;

/// What a first name stands for that the leaves `leaves` bring: each given by what the walk found for it, its path from a library's name on, and whether it stands in no braces. `None`:
/// no leaf brings it. As a rule there is one. An item and a module may share a name, and then a path goes on from the module, unless the scope checker finds that
/// the item has the next name for a member. A leaf in no braces names a module, also one that is no module by `mod` lines and is passed on by a row. Of other
/// leaves that share a name the scope checker refuses all but the first. `Err`: a leaf that brings it is refused, and why.
fn brought_by<'f>(
    leaves: impl Iterator<Item = (&'f Found, &'f str, bool)>,
) -> Option<Result<Nearer, WhyNot>> {
    let (mut module, mut item) = (None, None);
    for (found, whole, bare) in leaves {
        match &found.module {
            Err(why) => return Some(Err(why.clone())),
            Ok(_) if found.all || bare => module = module.or(Some(whole)),
            Ok(_) => item = item.or(Some(whole)),
        }
    }
    let nearer = |path: &str, item: Option<&str>| Nearer {
        path: path.to_string(),
        item: item.map(str::to_string),
        a_module: module.is_some(),
        covers_a_library: false,
    };
    match (module, item) {
        (Some(module), item) => Some(Ok(nearer(module, item))),
        (None, Some(item)) => Some(Ok(nearer(item, None))),
        (None, None) => None,
    }
}

/// A text whose header the tree was read from. A verdict rests on it as it rests on the texts of the modules that
/// were checked, so a session that stays, an editor's, holds the file on disk to it in the same way.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeaderRead {
    /// the module's name
    pub name: String,
    /// the file that holds the text. `None` for a text that is held in memory, and for a plug-in's, which need not be its
    /// file's own ([`crate::plugin::Plugin::place`]): no file is held to it
    pub path: Option<std::path::PathBuf>,
    /// [`ModuleText::source_hash`]
    pub hash: String,
}

impl HeaderRead {
    /// That the header of `text` was read, of which `look` was made.
    fn of(text: &ModuleText, look: &Look) -> HeaderRead {
        HeaderRead {
            name: text.name.clone(),
            path: text.path.clone().filter(|_| text.plugin.is_none()),
            hash: look.hash.clone(),
        }
    }
}

/// The entry of [`crate::interface::Texts`] for `module`, or `None` if it has no text and nothing is mounted in it. `hash`: of its text, if it has one.
pub(super) fn as_listed(
    module: &str,
    hash: Option<String>,
    resolve: &mut Resolve<'_>,
) -> Option<String> {
    // (so that the resolver knows its library)
    _ = resolve.named_whole(module);
    let (names, mounts) = (resolve.may_begin_with(module), resolve.mounts(module));
    let below = (mounts.children.iter()).filter(|it| first_name(&it.0) == module);
    let below = std::collections::BTreeSet::from_iter(below);
    let all = format!("{hash:?} {names:?} {:?} {below:?}", &*mounts.top);
    (hash.is_some() || !below.is_empty()).then(|| crate::artifact::sha256(all.as_bytes()))
}

/// A module's children, or why they cannot be seen. They stand in the order of their names ([`by_name`]), so that one is
/// found ([`line_of`]) without a walk of them all: a library's root may list thousands.
type Children = Result<std::sync::Arc<[Child]>, String>;

/// [`super::Modules::mounts`] and [`super::Modules::may_begin_with`]
type OfTheWriter = (
    std::sync::Arc<antt_text::show::Mounts>,
    Option<std::sync::Arc<[String]>>,
);

/// The text of the module `module`. A `use` line may name a built-in module, and a resolver is asked only for names that it gave out ([`super::Modules::read`]).
fn text_of(module: &str, resolve: &mut Resolve<'_>) -> Result<ModuleText, String> {
    match antt_text::show::first_name(module) == super::PRIM_MODULE_NAME {
        true => Err("it is one of antt's built-in modules, which have no file".to_string()),
        false => resolve.read(module),
    }
}

/// `mods` in the order of the names; of two lines for one name the one written first stands first.
fn by_name(mut mods: Vec<Child>) -> Vec<Child> {
    mods.sort_by(|a, b| a.name.cmp(&b.name));
    mods
}

/// That the header of the module `parent` cannot be read, so that nobody can tell whether it has the child `child`. The names as a text must write them.
fn cannot_be_seen(parent: &str, child: &str, why: &dyn std::fmt::Display) -> String {
    let (parent, child) = (crate::names::written(parent), crate::names::written(child));
    format!(
        "whether `{parent}` has a child module `{child}` cannot be seen: module `{parent}`: {why}"
    )
}

/// The first line written for `child` among `children`, which are [`by_name`].
fn line_of<'c>(children: &'c [Child], child: &str) -> Option<&'c Child> {
    let at = children.partition_point(|c| c.name.as_str() < child);
    children.get(at).filter(|c| c.name == child)
}

/// What has been seen through one resolver ([`crate::session::Modules::kept`]): of files, and of what plug-ins answered. Every
/// [`Tree`] that asks through that resolver is answered from here, so each thing is found out once for a resolver and not once for each tree.
/// It is as good as the files were when they were read: whoever keeps it after they may have changed empties it
/// first ([`Kept::forget`]). A copy of a resolver has a copy of it.
/// The files' texts are kept by one made for a run ([`Kept::for_a_run`]; [`crate::session::check_project`]), and by any other during
/// a check ([`Kept::keeps_texts`]). Else each text is read when asked for.
#[derive(Clone, Default)]
pub struct Kept {
    /// by module: its children or why they cannot be seen, and the text that they were read from, if from one
    children: Map<String, Seen>,
    /// by name: what its plug-in answered when it was asked for the module ([`crate::plugin::Plugin::module`]), so that the
    /// thread that checks asks once; with the text that the host's resolver gave for a module that is not built, or its refusal
    supplied: Map<String, Box<Result<ModuleText, crate::plugin::NotSupplied>>>,
    /// by module: its file's text as it was first read, and what was made of it. `None`: texts are not kept
    sources: Option<Map<String, Source>>,
    /// `sources` are another resolver's, and none is added ([`Kept::lent`])
    lent: bool,
    /// by path: what was read ahead ([`ReaderAhead`])
    ahead: OfThisCheck,
    /// while texts are kept: why a module's file could not be read (`true`), or why it is no module, as that was first found
    missing: Map<(String, bool), String>,
    /// while texts are kept: what stood at a path when it was first looked at
    paths: Map<std::path::PathBuf, Option<std::fs::FileType>>,
    pub(super) looked: crate::project::Looked,
    /// by the library that a path is written in, then by the path: what it names
    /// ([`crate::session::ProjectModules`]'s `resolve`)
    named: Map<usize, Map<String, Named>>,
}

/// A text, its hash, and its header if that was scanned. `None`: the resolver has the text.
type Read = Option<(std::sync::Arc<str>, String, Option<std::sync::Arc<Header>>)>;
type Ahead = std::sync::Mutex<Map<std::path::PathBuf, Read>>;

/// A copy has none of it, since a file may be another by the time that the copy is asked.
#[derive(Default)]
struct OfThisCheck(std::sync::Arc<Ahead>);

impl Clone for OfThisCheck {
    fn clone(&self) -> OfThisCheck {
        OfThisCheck::default()
    }
}

fn held<T>(it: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    it.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// A file's text as it was first read.
#[derive(Clone)]
struct Source {
    path: std::path::PathBuf,
    src: std::sync::Arc<str>,
    /// made when first asked for ([`Look::of`]), unless it was read ahead
    look: Option<Look>,
    /// likewise ([`hash_of`])
    hash: Option<String>,
}

/// What is made of a module's text before anything of it is checked.
#[derive(Clone, Debug)]
pub(crate) struct Look {
    /// [`ModuleText::source_hash`]
    pub hash: String,
    /// what its header says, or why that cannot be read, in the words that a check of the text would print
    pub header: Result<std::sync::Arc<Header>, String>,
}

/// What a path names: the module's name and the module, or why it names none.
pub(crate) type Named = Result<(String, crate::project::ModuleRef), WhyNot>;

/// A module's children or why they cannot be seen, and the text that they were read from, if from one.
type Seen = (Result<Vec<Child>, String>, Option<Box<HeaderRead>>);

/// What the header of a text says of the module's children, or why it cannot be read, and which text that was
/// ([`Tree::seen`]).
type Handed = (Result<Vec<Child>, String>, HeaderRead);

impl Kept {
    /// For one run, in which each file is to be read once and seen in one state: it keeps the files' texts too.
    pub(crate) fn for_a_run() -> Kept {
        Kept {
            sources: Some(Map::default()),
            ..Kept::default()
        }
    }

    /// For another resolver of the same project: the texts that are kept so far, so that it need not read them again.
    pub(crate) fn lent(&self) -> Kept {
        Kept {
            sources: self.sources.clone(),
            lent: true,
            ..Kept::default()
        }
    }

    /// Says whether texts are kept from here on, and gives what held until now. What was kept goes with a no. At any change only the children stay that were given, and not read off a text: a file may be another when it is next read.
    pub(crate) fn keeps_texts(&mut self, keeps: bool) -> bool {
        let kept = self.sources.take();
        let did = kept.is_some();
        self.sources = keeps.then(|| kept.unwrap_or_default());
        (self.children).retain(|_, (seen, from)| did == keeps || seen.is_ok() && from.is_none());
        self.missing.retain(|_, _| keeps);
        self.paths.retain(|_, _| keeps);
        if !keeps {
            self.forget_what_was_read_ahead();
        }
        did
    }

    pub(crate) fn missing(&self, module: &str, to_read: bool) -> Option<String> {
        let none = self.missing.is_empty();
        (!none).then(|| self.missing.get(&(module.to_string(), to_read)).cloned())?
    }

    pub(crate) fn keep_missing(&mut self, module: &str, to_read: bool, why: &str) {
        if self.sources.is_some() {
            (self.missing).insert((module.to_string(), to_read), why.to_string());
        }
    }

    pub(crate) fn what_is_at(
        &mut self,
        module: &str,
        path: &std::path::Path,
    ) -> Option<std::fs::FileType> {
        if let Some(known) = self.paths.get(path) {
            return *known;
        }
        let now = self.looked.at(module, path);
        if self.sources.is_some() {
            self.paths.insert(path.to_path_buf(), now);
        }
        now
    }

    pub fn forget(&mut self) {
        *self = match self.sources {
            Some(_) => Kept::for_a_run(),
            None => Kept::default(),
        };
    }

    /// The text of the module `module`'s file and where it lies, if it is kept.
    pub(crate) fn text(&self, module: &str) -> Option<(&std::path::Path, &std::sync::Arc<str>)> {
        (self.sources.as_ref()?.get(module)).map(|s| (s.path.as_path(), &s.src))
    }

    /// The file of the module `module`, at `path`, has been read.
    pub(crate) fn keep_text(
        &mut self,
        module: &str,
        path: &std::path::Path,
        src: &std::sync::Arc<str>,
    ) {
        if let Some(sources) = self.sources.as_mut().filter(|_| !self.lent) {
            let ahead = held(&self.ahead.0)
                .insert(path.to_path_buf(), None)
                .flatten();
            let ahead = ahead.filter(|it| std::sync::Arc::ptr_eq(&it.0, src));
            let source = Source {
                path: path.to_path_buf(),
                src: std::sync::Arc::clone(src),
                look: ahead.clone().and_then(|(_, hash, header)| {
                    let header = Ok(header?);
                    Some(Look { hash, header })
                }),
                hash: ahead.map(|it| it.1),
            };
            sources.insert(module.to_string(), source);
        }
    }

    /// What was kept of the text of `module` goes.
    pub(super) fn forget_the_text(&mut self, module: &str) {
        self.children.remove(module);
        self.supplied.remove(module);
        (self.sources.iter_mut()).for_each(|all| _ = all.remove(module));
    }

    /// Whether a file that was read or looked for is another now, but for the one at `but`, or could not be read.
    pub(super) fn has_changed(&self, but: &std::path::Path, helpers: usize) -> bool {
        let all = self.sources.iter().flat_map(|all| all.sorted());
        let all = Vec::from_iter(all.map(|it| it.1).filter(|it| it.path != but));
        // (a read of a FIFO would wait for ever)
        let same = |it: &Source| {
            it.path.is_file() && std::fs::read(&it.path).is_ok_and(|now| now == it.src.as_bytes())
        };
        self.looked.changed().iter().any(|it| it.0 != but)
            || self.missing.sorted().any(|it| it.0.1)
            || super::side_by_side(helpers, all, same).contains(&false)
    }

    /// Drops what was read ahead so far and not asked for.
    pub(super) fn let_go_of_what_was_read_ahead(&mut self) {
        *held(&self.ahead.0) = Map::default();
    }

    /// The same, and what jobs that still run will read is not seen.
    pub(super) fn forget_what_was_read_ahead(&mut self) {
        self.ahead = Default::default();
    }

    /// The text of the file at `path`: as it was read ahead, or else as it is now.
    pub(crate) fn read(&self, path: &std::path::Path) -> std::io::Result<std::sync::Arc<str>> {
        let ahead = (held(&self.ahead.0).get(path)).and_then(|it| Some(it.as_ref()?.0.clone()));
        ahead.map_or_else(|| std::fs::read_to_string(path).map(Into::into), Ok)
    }

    /// What its plug-in answered when it was asked for the module `name`, if it has been asked.
    pub(crate) fn supplied(
        &self,
        name: &str,
    ) -> Option<&Result<ModuleText, crate::plugin::NotSupplied>> {
        self.supplied.get(name).map(|it| &**it)
    }

    /// Remember that its plug-in answered `said` when it was asked for the module `name`.
    pub(crate) fn keep_supplied(
        &mut self,
        name: &str,
        said: &Result<ModuleText, crate::plugin::NotSupplied>,
    ) {
        self.supplied.insert(name.to_string(), said.clone().into());
    }

    /// What the path `written` in a module of the library `from` names, if that has been worked out.
    pub(crate) fn named(&self, from: usize, written: &str) -> Option<&Named> {
        self.named.get(&from)?.get(written)
    }

    /// Remember that the path `written` in a module of the library `from` names `named`.
    pub(crate) fn keep_named(&mut self, from: usize, written: &str, named: &Named) {
        let of_library = self.named.entry(from).or_default();
        of_library.insert(written.to_string(), named.clone());
    }
}

/// What reads ahead, on any thread, for a check through `resolve`. Whether a name is a module's is still decided when it is asked for.
pub(super) struct ReaderAhead {
    project: crate::project::Indexed,
    had: crate::hash::TextSet<String>,
    ahead: std::sync::Arc<Ahead>,
}

pub(super) fn reader_ahead(resolve: &mut Resolve<'_>) -> Option<ReaderAhead> {
    let project = crate::project::Indexed::new(resolve.project()?.0.clone());
    let kept = resolve.kept()?;
    let had = kept.sources.as_ref()?.sorted().map(|it| it.0.clone());
    let (had, ahead) = (had.collect(), kept.ahead.0.clone());
    Some(ReaderAhead {
        project,
        had,
        ahead,
    })
}

impl ReaderAhead {
    /// Reads and hashes the file of the module `name`, unless that is done, and with a `stack` scans its header: how long the file is, and the header.
    pub(super) fn read(
        &self,
        name: &str,
        stack: Option<antt_terms::StackBudget>,
    ) -> Option<(usize, Option<std::sync::Arc<Header>>)> {
        let module = (self.project.module_named(name)).filter(|_| !self.had.contains(name))?;
        self.project.usable_module(&module).ok()?;
        let path = self.project.path_of(&module).filter(|it| it.is_file())?;
        if held(&self.ahead).contains_key(&path) {
            return None;
        }
        let src = std::fs::read_to_string(&path).ok()?;
        let (bytes, hash) = (src.len(), crate::artifact::sha256(src.as_bytes()));
        // (a header that cannot be read is left to whoever asks for it)
        let header = stack.and_then(|stack| Some(Header::scanned(&src, stack).ok()?.into()));
        let read = Some((src.into(), hash, header.clone()));
        held(&self.ahead).entry(path).or_insert(read);
        Some((bytes, header))
    }

    /// A guess at the modules to which the `use` lines of the module `name` lead: of each path the longest beginning that has a file.
    pub(super) fn led_to(&self, name: &str, header: &Header) -> Vec<String> {
        let Some(from) = self.project.module_named(name) else {
            return Vec::new();
        };
        // (of a beginning: the module if it has a file; `None` if there is no folder either, so that nothing lies below)
        let look = |beginning: &str| {
            let module = self.project.resolve(from.library, beginning).ok()??;
            let path = self.project.path_of(&module)?;
            match path.is_file() {
                true => Some(Some(self.project.name_of(&module))),
                false => path.with_extension("").is_dir().then_some(None),
            }
        };
        let mut looked = crate::hash::TextMap::default();
        let (mut met, mut all) = (crate::hash::TextSet::default(), Vec::new());
        for path in header.paths.iter().map(|it| &it.whole) {
            let ends = path.match_indices('.').map(|it| it.0).chain([path.len()]);
            let beginnings = ends.map(|end| &path[..end]);
            let there = |it| looked.entry(it).or_insert_with(|| look(it)).clone();
            let longest = beginnings.map_while(there).flatten().last();
            all.extend(longest.filter(|it| met.insert(it.clone())));
        }
        all
    }
}

/// [`ReaderAhead::read`] of each of `names`, on this thread and up to seven of `helpers` more.
pub(super) fn read_ahead<'n>(
    names: impl Iterator<Item = &'n str>,
    resolve: &mut Resolve<'_>,
    helpers: usize,
) {
    let Some(reader) = (helpers > 0).then(|| reader_ahead(resolve)).flatten() else {
        return;
    };
    let plugins = resolve.plugins();
    let names = names.filter(|it| plugins.leave_to_a_file(it) && resolve.mark(it).is_none());
    let names = Vec::from_iter(names);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let next = || names.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
    let work = || std::iter::from_fn(next).for_each(|name| _ = reader.read(name, None));
    std::thread::scope(|scope| {
        let mut begun = super::Helpers::default();
        for _ in 0..helpers.min(7).min(names.len() / 8) {
            (begun.0).extend(std::thread::Builder::new().spawn_scoped(scope, work));
        }
        work();
    });
}

/// What `resolve` keeps of `text`, if it is a file's. (Only for the same bytes in memory: a resolver may hand out a newer text than it first read.)
fn kept_of<'r>(text: &ModuleText, resolve: &'r mut Resolve<'_>) -> Option<&'r mut Source> {
    (resolve.kept()?.sources.as_mut()?.get_mut(&text.name))
        .filter(|source| text.plugin.is_none() && std::sync::Arc::ptr_eq(&source.src, &text.src))
}

/// [`ModuleText::source_hash`], made once of a file's text that `resolve` keeps.
pub(crate) fn hash_of(text: &ModuleText, resolve: &mut Resolve<'_>) -> String {
    match kept_of(text, resolve) {
        Some(source) => (source.hash.get_or_insert_with(|| text.source_hash())).clone(),
        None => text.source_hash(),
    }
}

impl Look {
    /// [`Look::of`] the text of a module that its plug-in fills.
    pub(super) fn of_what_is_built(text: &ModuleText) -> Option<Look> {
        let header = Header::of_what_is_stated(text.plugin.as_ref()?.built.as_ref()?);
        let (hash, header) = (text.source_hash(), Ok(header.into()));
        Some(Look { hash, header })
    }

    /// The look of `text`: the one that `resolve` keeps for this very text, or one made now, and kept if `resolve` keeps the
    /// text. `Err`: there was no stack left to read the header with. That says where the caller stands and nothing of
    /// the text, so it is not kept.
    pub(crate) fn of(
        text: &ModuleText,
        stack: antt_terms::StackBudget,
        resolve: &mut Resolve<'_>,
    ) -> Result<Look, NoStack> {
        if let Some(look) = kept_of(text, resolve).and_then(|source| source.look.clone()) {
            return Ok(look);
        }
        // (the text of a module that its plug-in fills is for places, and is not read as a file's is: its `use` lines are stated
        // with the module)
        if let Some(look) = Look::of_what_is_built(text) {
            return Ok(look);
        }
        let header = match Header::scanned(&text.src, stack) {
            Ok(header) => Ok(std::sync::Arc::new(header)),
            Err(Unread::Said(why)) => Err(why),
            Err(Unread::NoStack) => return Err(NoStack),
        };
        let look = Look {
            hash: hash_of(text, resolve),
            header,
        };
        if let Some(source) = kept_of(text, resolve) {
            source.look = Some(look.clone());
        }
        Ok(look)
    }
}

/// The bit that stands for the `mod` line of a child of `parent` ([`Tree::lines_not_pub`]). From 64 modules down the lines share the last.
fn bit_of_a_child(parent: &str) -> u64 {
    1 << parent.matches('.').count().min(63)
}

/// A part of a module as a session holds it ([`crate::carried::as_one`]): its bytes, and its header parsed.
pub(crate) type Part = std::sync::Arc<(super::Lent, crate::artifact::Header)>;

/// The `mod` lines read so far, by module: what a [`Tree`] knows of who is whose child. A scope check is handed them as they stand when it begins ([`Tree::mod_lines`]), and asks them at each step
/// down a dotted name ([`ModLines::child`]).
#[derive(Clone, Default)]
pub(crate) struct ModLines {
    mods: Map<String, Children>,
    /// those of `mods` whose children were given and not read off a header ([`crate::session::Modules::children_given`])
    given: crate::hash::Set<String>,
    /// [`Tree::children`]'s answer for a module under a root whose library is not at hand: kept, once it is no refusal
    with_parts: Map<String, Children>,
}

impl ModLines {
    /// [`Tree::child`] by the lines read so far. `None`: nobody has asked for the children of `parent`, so its lines have not been read. (A module whose header cannot be read has no child,
    /// as for [`Tree::find`]: it is that module which cannot be had.)
    pub(crate) fn child(
        &self,
        parent: &str,
        child: &str,
        from: &str,
    ) -> Option<Result<Option<bool>, WhyNot>> {
        let children = (self.with_parts.get(parent)).or_else(|| self.mods.get(parent))?;
        Some(match children {
            Ok(children) => self.child_among(children, parent, child, from),
            Err(_) => Ok(None),
        })
    }

    /// Whether the children of `parent` are read off its own `mod` lines, with none given by a host or a part, and none is `child`.
    pub(crate) fn states_no_child(&self, parent: &str, child: &str) -> bool {
        !self.given.contains(parent) && self.lacks_the_child(parent, child)
    }

    /// Whether the children of `parent` are known from its `mod` lines or its host, not from parts, and none is `child`.
    pub(crate) fn lacks_the_child(&self, parent: &str, child: &str) -> bool {
        !self.with_parts.contains_key(parent)
            && matches!(self.mods.get(parent), Some(Ok(all)) if line_of(all, child).is_none())
    }

    /// The mounts by which paths are written for a reader of the module `from`: the children that it can name come first, since one library may be mounted as several children.
    pub(crate) fn mounts_for(
        &self,
        from: &str,
        resolve: &mut Resolve<'_>,
    ) -> antt_text::show::Mounts {
        let mut mounts = resolve.mounts(from);
        let shut = |(child, _): &(String, String)| {
            child.match_indices('.').any(|(dot, _)| {
                let next = antt_text::show::first_name(&child[dot + 1..]);
                !matches!(self.child(&child[..dot], next, from), Some(Ok(Some(_))))
            })
        };
        if mounts.a_library_is_several_children() {
            let mut all = mounts.children.to_vec();
            all.sort_by_cached_key(shut);
            mounts.children = all.into();
        }
        mounts
    }

    /// The names of the children of `parent`, by the lines read so far.
    pub(crate) fn children(&self, parent: &str) -> impl Iterator<Item = &str> {
        let children = (self.with_parts.get(parent)).or_else(|| self.mods.get(parent));
        (children.into_iter().flatten())
            .flat_map(|children| children.iter())
            .map(|child| child.name.as_str())
    }

    /// [`Tree::child`], given the children of `parent` ([`Tree::children`]).
    fn child_among(
        &self,
        children: &[Child],
        parent: &str,
        child: &str,
        from: &str,
    ) -> Result<Option<bool>, WhyNot> {
        match line_of(children, child) {
            None => Ok(None),
            Some(line) if line.public || ModuleExports::seen_whole_from(parent, from) => {
                Ok(Some(line.public))
            }
            Some(_) => Err(WhyNot::Private {
                parent: parent.to_string(),
                child: child.to_string(),
                named_from: Some(from.to_string()),
                children_given: self.given.contains(parent),
            }),
        }
    }
}

/// `whole`, which is what `path` says from a library's name on, from the name of the library that is mounted on its way, if one is; and how many names
/// fewer that has.
fn below_a_mount(
    path: &UsePath,
    whole: &str,
    from: &str,
    resolve: &mut Resolve<'_>,
) -> (String, usize) {
    let module = match path.ends_in_an_item || path.form == Some(LeafForm::Item) {
        true => whole.rsplit_once('.').map_or("", |(before, _)| before),
        false => whole,
    };
    match resolve.mounts(from).whole_below(module) {
        Some((below, names)) => (format!("{below}{}", &whole[module.len()..]), names - 1),
        None => (whole.to_string(), 0),
    }
}

/// Whether a path that is written in `from` can begin at the top with the name `first`.
fn begins_a_path(first: &str, from: &str, resolve: &mut Resolve<'_>) -> bool {
    let mounts = resolve.mounts(from);
    (!mounts.hide(first)
        && resolve
            .resolve(Some(from), first)
            .is_ok_and(|name| name == first))
        || mounts.lie_below(first)
        || mounts.whole(first).is_some()
}

/// The parts that the session was handed, each read when it is first asked for, or ahead of that.
#[derive(Default)]
pub(crate) struct Parts {
    below: super::Lower,
    names: std::sync::OnceLock<(super::below::PartNames, Option<String>)>,
    read: std::sync::Mutex<Map<String, Option<Result<Part, String>>>>,
    /// [`Parts::read_ahead`]. `None`: [`Parts::of`] reads it itself: it asked first, no usable part was read, or the part was let go.
    ahead: std::sync::Mutex<Map<String, std::sync::Arc<std::sync::OnceLock<Option<Part>>>>>,
    /// [`Parts::read_marks_ahead`]: the modules for which it was done, and what it read, by the row of `names`
    marks: std::sync::Mutex<(crate::hash::TextSet<String>, Map<usize, u64>)>,
}

/// A row of [`Parts::names`], with its number.
type Row<'n> = (usize, &'n (Box<str>, u32));

/// Of the rows `under` a module, the first part of each child in each directory, which [`Tree::marks_by_parts`] always asks about. (From 64 modules down, all of them.)
fn firsts<'n>(module: &str, under: impl Iterator<Item = Row<'n>>) -> impl Iterator<Item = Row<'n>> {
    let (bit, mut met) = (bit_of_a_child(module), crate::hash::Set::new());
    let from = module.len() + 1;
    under
        .filter(move |(_, it)| met.insert((it.0[from..].split('.').next(), it.1)) || bit == 1 << 63)
}

/// The rows of the names that begin with `prefix`, which stand together.
fn under<'n>(
    names: &'n [(Box<str>, u32)],
    prefix: &'n str,
) -> impl Iterator<Item = Row<'n>> + Clone {
    let from = names.partition_point(|it| *it.0 < *prefix);
    let rows = (from..).zip(&names[from..]);
    rows.take_while(move |(_, it)| it.0.starts_with(prefix))
}

/// [`lines_not_pub`] of each.
fn marks_of(below: &super::Lower, rows: &[Row<'_>]) -> Vec<(usize, Option<u64>)> {
    let read = |rows: &[Row<'_>]| {
        let stated = |it: &(Box<str>, u32)| lines_not_pub(&below[it.1 as usize], &it.0);
        Vec::from_iter(rows.iter().map(|(row, it)| (*row, stated(it))))
    };
    below.in_shares((rows, rows.len()), read).concat()
}

impl Parts {
    /// The names of the modules of which the directories below hold a part.
    fn names(&self) -> &super::below::PartNames {
        let (names, unread) = self.names_untold();
        (unread.iter()).for_each(|what| self.below.could_not_read(what));
        names
    }

    fn names_untold(&self) -> &(super::below::PartNames, Option<String>) {
        (self.names).get_or_init(|| super::below::names_of_parts(&self.below))
    }

    /// What a thread that reads ahead goes by: the directories with no further threads, and the names. `None`: a folder could not be listed, which it is not for that thread to tell.
    fn for_reading_ahead(&self) -> Option<(super::Lower, &super::below::PartNames)> {
        let (names, unread) = self.names_untold();
        let mut alone = self.below.clone();
        alone.helpers = 0;
        unread.is_none().then_some((alone, names))
    }

    /// The part of the module `name` ([`crate::carried`]): all that the directories below hold
    /// of it, joined. `None`: they hold none. `Err`: why what they hold cannot be used.
    pub(crate) fn of(&self, name: &str) -> Option<Result<Part, String>> {
        let mut read = (self.read.lock()).unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(known) = read.get(name) {
            return known.clone();
        }
        let ahead = self.cell(name).get_or_init(|| None).clone();
        let part = match ahead.filter(|_| self.below.unread().is_none()) {
            Some(part) => Some(Ok(part)),
            None => self.joined(
                name,
                super::below::parts_of(&self.below, self.listed(), name),
            ),
        };
        match &part {
            Some(Ok(it)) => it.0.2.iter().for_each(|afar| afar.tells_from_now_on()),
            Some(Err(why)) if why.contains(UNREAD) => {
                (self.below).could_not_read(&format_args!("a part of module {name}"))
            }
            _ => {}
        }
        read.insert(name.to_string(), part.clone());
        part
    }

    /// The copies of that part, each by itself.
    fn apart(&self, name: &str) -> Vec<Part> {
        let all = super::below::parts_of(&self.below, self.listed(), name).into_iter();
        Vec::from_iter(all.filter_map(|it| self.joined(name, vec![it])?.ok()))
    }

    /// Reads what [`Parts::of`] will be asked for, on any thread. It gives the part, if that can be used.
    pub(super) fn read_ahead(&self, name: &str) -> Option<Part> {
        let read = || {
            let (alone, _) = self.for_reading_ahead()?;
            match super::below::copies_of(&alone, self.listed(), name) {
                (found, None) => self.joined(name, found)?.ok(),
                (_, Some(_)) => None,
            }
        };
        self.cell(name).get_or_init(read).clone()
    }

    /// Reads what [`Tree::marks_by_parts`] will want for the children of `module`, on any thread, once.
    pub(super) fn read_marks_ahead(&self, module: &str) {
        let marks = || (self.marks.lock()).unwrap_or_else(std::sync::PoisonError::into_inner);
        let is_new = marks().0.insert(module.to_string());
        if let Some((alone, names)) = is_new.then(|| self.for_reading_ahead()).flatten() {
            let prefix = format!("{module}.");
            let rows = Vec::from_iter(firsts(module, under(names, &prefix)));
            let read = marks_of(&alone, &rows).into_iter();
            (marks().1).extend(read.filter_map(|(row, it)| Some((row, it?))));
            self.read_ahead(module);
        }
    }

    /// Lets go of what was read ahead. No part is read ahead twice.
    pub(super) fn forget_what_was_read_ahead(&self) {
        use std::sync::PoisonError;
        let none = std::sync::Arc::new(None.into());
        let mut ahead = self.ahead.lock().unwrap_or_else(PoisonError::into_inner);
        ahead.for_each_value_mut(|_, it| *it = std::sync::Arc::clone(&none));
        (self.marks.lock().unwrap_or_else(PoisonError::into_inner)).1 = Map::default();
    }

    fn cell(&self, name: &str) -> std::sync::Arc<std::sync::OnceLock<Option<Part>>> {
        let mut all = (self.ahead.lock()).unwrap_or_else(std::sync::PoisonError::into_inner);
        all.entry(name.to_string()).or_default().clone()
    }

    /// [`Parts::names`], if an archive is to be asked by them.
    fn listed(&self) -> &[(Box<str>, u32)] {
        match self.below.iter().any(|b| b.archive.is_some()) {
            true => self.names(),
            false => &[],
        }
    }

    fn joined(
        &self,
        name: &str,
        mut found: Vec<crate::carried::Met>,
    ) -> Option<Result<Part, String>> {
        // (A module's parts are used only if each fits this check's limits. One that does not fit replaces them all, so that the check reports that limit for the module.)
        if let Some(limits) = self.below.limits.filter(|_| found.len() > 1) {
            let unfit = |(part, _): &crate::carried::Met| {
                let header = crate::artifact::Header::but_the_interface(part);
                header.is_ok_and(|it| it.not_for(&limits).is_some())
            };
            if let Some(at) = found.iter().position(unfit) {
                found = vec![found.swap_remove(at)];
            }
        }
        (!found.is_empty()).then(move || {
            // (a module that an unread folder would have listed has had no line to be held to)
            self.below.unread().map_or(Ok(()), Err)?;
            let (bytes, header) = crate::carried::as_one(found).inspect_err(|why| {
                if !(why.starts_with(crate::carried::DISAGREE) || why.contains(UNREAD)) {
                    _ = self.below.damaged.set(());
                }
            })?;
            let of_an_interface = header.source == crate::carried::OF_AN_INTERFACE;
            match of_an_interface == self.below.over_interfaces || self.below.limits.is_none() {
                _ if header.module != name => {
                    Err(format!("it is a part of module {}", header.module))
                }
                true => Ok(std::sync::Arc::new((bytes, header))),
                false if of_an_interface => Err(crate::carried::UNTOLD.into()),
                false => Err(crate::carried::PLAIN.into()),
            }
        })
    }
}

/// What the parts say of the `mod` lines: the modules whose children they tell, and of those children the ones that are not `pub`, by their whole names. It follows from the parts alone.
#[derive(Default)]
pub(super) struct LinesByParts {
    pub of: crate::hash::TextSet<String>,
    pub not_pub: crate::hash::TextSet<String>,
}

/// The tree of modules, as far as its `mod` lines have been read.
pub(crate) struct Tree {
    /// the budget of the thread that reads the headers
    stack: antt_terms::StackBudget,
    /// (shared with the scope checks that were handed them; none of those is at work while the tree reads on, so nothing is copied)
    lines: std::sync::Arc<ModLines>,
    /// the texts whose headers were read for that, in the order read ([`Tree::read`])
    read: Vec<HeaderRead>,
    /// those of them that nobody has taken yet, each with what was made of it: a graph that this tree belongs to takes
    /// them from here when it comes to the module ([`Tree::taken`]), so that a text is read, hashed and scanned once
    texts: Map<String, (ModuleText, Look)>,
    /// the other way about: of a text that the graph read first ([`Tree::seen`]), what its header says, for whoever asks
    /// for the module's children later. Nobody has asked yet, so no verdict rests on it and it is not among `read`
    handed: Map<String, Handed>,
    /// the directories in which parts of modules are looked for ([`Tree::part`]); none in a session without a cache
    pub(crate) below: super::Lower,
    /// what those directories hold
    parts: Option<std::sync::Arc<Parts>>,
    /// [`super::below::lines_not_pub`], by the row of [`Parts::names`], which are never replaced: read once
    not_pub_by_parts: Map<usize, Option<u64>>,
    /// [`Parts::apart`], once asked
    apart: Map<String, Vec<Part>>,
    /// [`LinesByParts`], as the record has them, and those that this run has found
    pub(super) by_parts: [LinesByParts; 2],
    /// the modules for which [`Tree::text_of_a_part`] answered with a part, the plug-in having none
    as_parts: crate::hash::Set<String>,
    /// for the header that [`Tree::find_all`] is at work on: the path in front of the braces of each leaf marked `syntax`, if
    /// no plug-in is registered for that path
    by_syntax: Vec<String>,
    /// by module, once [`Tree::find_all`] has read its header: [`Tree::heads`]
    scopes: Map<String, std::sync::Arc<Heads>>,
    /// the header of each module whose text the tree or the graph has read
    headers: Map<String, std::sync::Arc<Header>>,
    /// [`Tree::rows_of`], once asked. `None`: the module's header is being read for them
    rows: Map<String, Option<Rows>>,
    /// modules that are known to have no `pub` row among [`Tree::rows_of`]
    show_no_row: crate::hash::TextSet<String>,
    /// [`Tree::shows_no_row`] learns nothing new
    asks_for_all_rows: bool,
    /// [`Tree::rows_of`] was asked for a module whose header it was reading
    met_a_circle: bool,
    /// [`Tree::find_all`] is at work on a header for [`Tree::rows_of`]
    for_its_rows: bool,
    /// [`Tree::is_told`]
    told: Vec<Link>,
    /// Where [`Tree::find`] last came by `mod` lines alone, one name before its path's end: the writer, that beginning, the module, and whether its line is `pub`. The leaves of one
    /// line begin alike.
    came_to: (String, String, String, bool),
    /// [`Tree::children`] of modules that are at hand
    children_at_hand: Map<String, std::sync::Arc<[Child]>>,
    /// [`Tree::of_the_writer`], of the last one
    last_writer: Option<(String, OfTheWriter)>,
    /// By beginning: the module to which `pub` lines alone led, for each list of [`super::Modules::may_begin_with`].
    #[allow(clippy::type_complexity)]
    came_in_public: crate::hash::TextMap<String, Vec<(std::sync::Arc<[String]>, String)>>,
    /// The modules that [`Tree::out_of_reach`] has let someone name, each with the length in bytes of the name of the lowest module above it whose line on the way is not `pub`. 0: every line is `pub`.
    reached: Map<String, usize>,
}

impl Tree {
    pub(crate) fn new(stack: antt_terms::StackBudget) -> Tree {
        Tree {
            stack,
            lines: Default::default(),
            read: Vec::new(),
            texts: Map::default(),
            handed: Map::default(),
            below: Default::default(),
            parts: None,
            not_pub_by_parts: Map::default(),
            apart: Map::default(),
            by_parts: Default::default(),
            as_parts: Default::default(),
            by_syntax: Vec::new(),
            scopes: Map::default(),
            headers: Map::default(),
            rows: Map::default(),
            show_no_row: Default::default(),
            asks_for_all_rows: false,
            met_a_circle: false,
            for_its_rows: false,
            told: Vec::new(),
            came_to: Default::default(),
            children_at_hand: Default::default(),
            last_writer: None,
            came_in_public: Default::default(),
            reached: Map::default(),
        }
    }

    /// The `mod` lines read so far, as they stand now: what the tree reads after this is not seen through them.
    pub(crate) fn mod_lines(&self) -> std::sync::Arc<ModLines> {
        std::sync::Arc::clone(&self.lines)
    }

    /// Whether the lines of `module` have been read, and give it no child.
    pub(crate) fn has_no_child(&self, module: &str) -> bool {
        matches!(self.lines.mods.get(module), Some(Ok(children)) if children.is_empty())
    }

    fn lines_mut(&mut self) -> &mut ModLines {
        std::sync::Arc::make_mut(&mut self.lines)
    }

    /// Has the `mod` lines of the module `module` and of the modules above it read, if they have not been. The graph calls this for each module that enters it, also one to which no path
    /// has led. So whoever comes to hold a module's table has been handed that module's lines too ([`ModLines::child`]), and it is known who may name the module ([`Tree::private_to`]).
    pub(crate) fn read_the_lines_down_to(&mut self, module: &str, resolve: &mut Resolve<'_>) {
        let above = module.match_indices('.').map(|(dot, _)| &module[..dot]);
        for it in above.chain([module]) {
            _ = self.children(it, resolve);
        }
    }

    /// The text of the module `module` is known to have no `mod` line, so its header need not be read for them.
    pub(crate) fn knows_of_no_line(&mut self, module: &str) {
        if !self.lines.mods.contains_key(module) {
            (self.lines_mut().mods).insert(module.to_string(), Ok(Default::default()));
        }
    }

    /// Reads the lines on the way to each child at which a library is mounted. Of each line, from the root down: whether it is `pub`, if it could be read.
    pub(crate) fn lines_above_the_mounted(
        &mut self,
        resolve: &mut Resolve<'_>,
    ) -> Vec<Vec<Option<bool>>> {
        let mounts = resolve.mounts("");
        (mounts.children.iter())
            .map(|(child, _)| {
                let public = |(dot, _)| {
                    let (parent, next) = (&child[..dot], child[dot + 1..].split('.').next()?);
                    Some(line_of(&self.children(parent, resolve).ok()?, next)?.public)
                };
                child.match_indices('.').map(public).collect()
            })
            .collect()
    }

    /// The part that stands for the module `name` in this session, if its plug-in had no such module ([`Tree::text_of_a_part`]).
    pub(crate) fn stands_as_a_part(&mut self, name: &str) -> Option<Part> {
        match self.as_parts.contains(name) {
            true => self.part(name)?.ok(),
            false => None,
        }
    }

    /// [`crate::carried::shown_by`] the part that can stand for the module `name`.
    fn shown_by_its_part(
        &mut self,
        name: &str,
        resolve: &mut Resolve<'_>,
    ) -> Option<crate::carried::RowsAndChildren> {
        resolve.plugins().lack(name).then_some(())?;
        let shown = crate::carried::shown_by(&self.part(name)?.ok()?.1)?;
        (self.as_parts.contains(name) || resolve.no_module(name).is_some()).then_some(shown)
    }

    pub(super) fn is_a_part_that_shows_nothing(&mut self, name: &str) -> bool {
        (self.stands_as_a_part(name)).is_some_and(|it| crate::carried::shown_by(&it.1).is_none())
    }

    /// The children of `module` that are named like an item of it, each with whether it is `pub`. Before a dot such a name means the child, also where that is barred.
    /// `by_lines`: its text has `mod` lines. (A child that a plug-in gives has no item beside it.)
    pub(super) fn children_beside_an_item(
        &mut self,
        (module, by_lines): (&str, bool),
        resolve: &mut Resolve<'_>,
    ) -> Vec<(String, bool)> {
        if let Some(part) = self.stands_as_a_part(module) {
            return crate::carried::beside_an_item(&part.1);
        }
        let declared = by_lines
            .then(|| self.declared_in(module, resolve))
            .flatten();
        let children = self.children_of(module, resolve).unwrap_or_default();
        let takes = |item: &String, child: &Child| {
            crate::scope::takes_the_name(item, &atoms::Unmarked::of(&child.name))
        };
        (children.iter())
            .filter(|child| declared.iter().flatten().any(|item| takes(item, child)))
            .map(|child| (child.name.clone(), child.public))
            .collect()
    }

    /// The modules that the `pub` rows of the module `module` denote, or whose named blocks they may.
    pub(super) fn passed_on_by(&mut self, module: &str, resolve: &mut Resolve<'_>) -> Vec<String> {
        let rows = self.rows_of(module, resolve).ok().flatten();
        let rows = rows.iter().flat_map(|rows| rows.sorted());
        let mut all =
            Vec::from_iter(rows.filter_map(|(_, (of, public))| of.clone().filter(|_| *public)));
        // (no header shows a named block: a line or a glob that ends short of its last name may lead to one, also through further such lines)
        let named = |d: &_| matches!(d, crate::cst::Decl::Module { name: Some(_), .. });
        let short = |it: &(&UsePath, Found)| {
            it.0.public && it.0.form == Some(LeafForm::Module) && !it.1.all
        };
        let (plugins, mut met) = (resolve.plugins(), crate::hash::TextSet::default());
        let mut todo = vec![module.to_string()];
        while let Some(it) = todo.pop() {
            if !met.insert(it.clone()) {
                continue;
            }
            let part = plugins.lack(&it).then(|| self.part(&it)?.ok()).flatten();
            let has_blocks = match &part {
                Some(part) => antt_formats::parts::its_line_has(&part.1, "\"blocks\""),
                None => {
                    (it != module && plugins.of_module(&it).is_none())
                        && (self.parsed(&it, resolve))
                            .is_some_and(|it| it.2.decls.iter().any(named))
                }
            };
            all.extend((part.iter()).flat_map(|it| crate::carried::homes_of_blocks(&it.1)));
            if let (None, Ok(Some(header))) = (part, self.header_of(&it, resolve)) {
                let found = header
                    .paths
                    .iter()
                    .zip(self.find_all(&header, &it, resolve));
                todo.extend((found.filter(short)).filter_map(|(_, it)| it.denotes.or(it.ends_in)));
            }
            all.extend((has_blocks && it != module).then_some(it));
        }
        all
    }

    /// The module `name` stands as a part, which has not been read.
    pub(super) fn is_a_part(&mut self, name: &str) -> std::sync::Arc<Parts> {
        self.as_parts.insert(name.to_string());
        self.parts()
    }

    /// [`Tree::parts`], once one has been asked for.
    pub(super) fn parts_found(&self) -> Option<std::sync::Arc<Parts>> {
        self.parts.clone()
    }

    pub(super) fn parts(&mut self) -> std::sync::Arc<Parts> {
        let over = || Parts {
            below: self.below.clone(),
            ..Default::default()
        };
        std::sync::Arc::clone(self.parts.get_or_insert_with(|| over().into()))
    }

    /// [`Parts::of`]
    pub(super) fn part(&mut self, name: &str) -> Option<Result<Part, String>> {
        self.parts().of(name)
    }

    /// ONE NAME, ONE OWNER: why the module `name` may not enter the graph, whoever names it. A whole name does not say where its module ends, so no module may have names under a child's.
    /// A module above that has a text or a list must list the child, and then the scope check keeps that name free. A part is asked by its index, also of the children that it lists.
    pub(super) fn has_no_place(&mut self, name: &str, resolve: &mut Resolve<'_>) -> Option<String> {
        let plugins = resolve.plugins();
        let own = plugins.lack(name).then(|| self.part(name)?.ok()).flatten();
        let mut own = (own.iter()).flat_map(|it| crate::carried::children_listed(&it.1));
        let below = own.find_map(|child| self.its_part_has_names_under(name, &child.0));
        let on_the_way = |(dot, _)| {
            let (above, next) = (&name[..dot], antt_text::show::first_name(&name[dot + 1..]));
            let lacks = plugins.lack(above);
            let both = lacks.then(|| self.its_part_has_names_under(above, next));
            both.flatten().or_else(|| match self.children_stated(above, resolve) {
                Ok(all) if line_of(&all, next).is_some() => None,
                it if (lacks || it.is_err()) && text_of(above, resolve).is_err() => None,
                Ok(_) => {
                    let [of, it] = [above, next].map(crate::names::written);
                    Some(format!(
                        "`{of}` has no child module `{it}` in this check: run that step again, or give `{of}` that child"
                    ))
                }
                Err(why) => Some(cannot_be_seen(above, next, &why)),
            })
        };
        below.or_else(|| name.match_indices('.').find_map(on_the_way))
    }

    /// Whether each module above `name` whose children can be told lists the one on the way.
    pub(super) fn is_named(&mut self, name: &str, resolve: &mut Resolve<'_>) -> bool {
        name.match_indices('.').all(|(dot, _)| {
            let next = antt_text::show::first_name(&name[dot + 1..]);
            let all = self.children_stated(&name[..dot], resolve);
            all.ok().is_none_or(|all| line_of(&all, next).is_some())
        })
    }

    /// The lines that were read in the modules `checked`, the `pub` ones of `shown`, and those on the way to `checked` and to `parts`.
    pub(super) fn lines_to<'n>(
        &'n self,
        (checked, parts): (&'n std::collections::BTreeSet<String>, &'n [String]),
        shown: impl Iterator<Item = &'n String>,
        resolve: &mut Resolve<'_>,
    ) -> crate::interface::Lines {
        let mounts = resolve.mounts("");
        let read = |it: &str| self.lines.mods.get(it)?.as_deref().ok();
        let on_the_way = checked.iter().chain(parts).flat_map(|name| {
            name.match_indices('.').filter_map(|(dot, _)| {
                let next = antt_text::show::first_name(&name[dot + 1..]);
                Some((&name[..dot], line_of(read(&name[..dot])?, next)?))
