// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators that a text's header brings, with their fixities, for `antt fmt`. They are read off the texts of the modules that the header names. Nothing is checked.

use super::entry::GuestUse;
use super::texts::InHand;
use super::tree::{Found, Header, Heads, Tree, UsePath};
use super::{
    AXIOM_MODULE_NAME, AXIOM_SRC, DERIVE_MODULE_NAME, DERIVE_SRC, Modules, NoModules,
    PRIM_MODULE_NAME, PRIM_SRC, ProjectModules, Resolve, is_builtin_module, native_modules,
};
use crate::cst::{ConDecl, Cst, Decl, Expr, FieldDecl, Item};
use crate::hash::{TextMap, TextSet};
use crate::project::{ModuleRef, Project};
use crate::scope::ModuleExports;
use crate::token::{Rw, TokIx, TokKind, Tokens};
use antt_terms::StackBudget;
use antt_terms::native::NativeSet;
use antt_text::atoms;
use antt_text::show::{Assoc, Fixity};
use std::collections::VecDeque;
use std::rc::Rc;

/// An operator's name, and its fixity if it has one. Written behind a module, its first part includes the module: `◌X.*◌`. An entry with no hole is a dotted name of which it is not known whether it begins an operator.
pub type Operator = (String, Option<Fixity>);

/// Whether the dotted `name` is the first part of one of `all`, or may be.
pub(crate) fn may_begin_one(all: &[Operator], name: &str) -> bool {
    (all.iter()).any(|it| atoms::atoms(&it.0).next() == Some(name))
}

/// What a fixity line states that begins with these two tokens.
pub(crate) fn fixity(word: TokKind, level: TokKind) -> Option<Fixity> {
    let assoc = match word {
        TokKind::Rw(Rw::Infix) => Assoc::Non,
        TokKind::Rw(Rw::Infixl) => Assoc::Left,
        TokKind::Rw(Rw::Infixr) => Assoc::Right,
        _ => return None,
    };
    match level {
        TokKind::Numeral(level) => Some(Fixity { assoc, level }),
        _ => None,
    }
}

/// A module, and the names to follow in its table.
type Way = (String, Vec<String>);

/// What a module's text says of operators.
#[derive(Default)]
struct Said {
    /// its key in [`Reader::said`]: the module's name, or none for the text in hand
    kept_as: String,
    /// the names of its named blocks, behind which nothing is sure
    blocks: TextSet<String>,
    /// the names that lines below its header bring
    late: TextSet<String>,
    module: String,
    has_children: bool,
    /// a host fills it, or its text is empty, as a host may hand over for a module that it makes
    unseen: bool,
    /// those that it declares
    own: TextMap<String, Option<Fixity>>,
    /// the names that it declares, private ones too
    declares: TextSet<String>,
    /// the fields and the constructors of its types, as `Type.◌op◌`
    members: TextMap<String, Option<Fixity>>,
    /// the names on its fixity lines, in whatever block ([`stated`])
    stated: TextMap<String, Option<Fixity>>,
    header: Header,
    found: Vec<Found>,
    heads: Heads,
}

impl Said {
    /// The header's leaves, but for those in named blocks; of the text in hand, also all that stand below the header.
    fn rows(&self) -> impl DoubleEndedIterator<Item = (&UsePath, &Found)> + Clone {
        let all = self.header.paths.iter().zip(&self.found);
        all.filter(|it| it.0.block.as_ref().is_none_or(String::is_empty))
    }

    /// What its fixity lines state of an operator that its `use` lines bring.
    fn restated(&self, name: &str) -> Option<Fixity> {
        let brought = self.rows().any(|it| it.0.local == name);
        self.stated.get(name).copied()?.filter(|_| brought)
    }

    /// Where a leaf of this header leads. Its first name may stand for an item that another leaf brings, as in `use M.{R}` and `use R.{◌+◌}`. If it stands for an item and
    /// for a module, there are two ways, and the item's, which is to be tried first, is the last.
    fn ways(&self, path: &UsePath, found: &Found) -> Result<Vec<Way>, String> {
        let nearer = path.places.last().and_then(|place| self.heads.get(place));
        // (A line among the declarations may begin at a named block. What else the text declares is no module and covers none, so it counts only where the line leads nowhere.)
        let first = antt_text::show::first_name(&path.whole);
        let (a_block, declared) = (self.blocks.contains(first), self.declares.contains(first));
        let own = match found.module {
            Ok(_) => a_block && declared,
            Err(_) => a_block || declared,
        };
        if own && path.block.is_some() && !path.rooted {
            let rest = path.whole.split('.').map(String::from).collect();
            return Ok(vec![(self.kept_as.clone(), rest)]);
        }
        let way = |through: Option<&String>, found: &Found, names: usize| {
            let below = through.and_then(|it| it.strip_prefix(&found.written)?.strip_prefix('.'));
            let rest = below.into_iter().flat_map(|it| it.split('.'));
            let rest = rest.chain(path.whole.split('.').skip(names));
            let module = found.module.clone().map_err(|why| why.words())?;
            Ok((module, rest.map(String::from).collect()))
        };
        let item = nearer.and_then(|it| it.item.as_ref());
        let brings_it = (self.rows().filter(|_| item.is_some()))
            .find(|(other, led)| other.local == first && brings_an_item(other, led));
        let own = way(nearer.map(|it| &it.path), found, found.names);
        let behind_the_item = brings_it.map(|(_, led)| way(item, led, 1));
        [own].into_iter().chain(behind_the_item).collect()
    }

    /// The module whose names a glob of this header brings. `None`: it leads to no module below this one, so the checker refuses it and it brings nothing (docs/packaging.md §1.1).
    fn globbed<'f>(&self, found: &'f Found) -> Result<Option<&'f String>, String> {
        let below =
            |it: &&String| **it != self.module && ModuleExports::seen_whole_from(&self.module, it);
        match &found.module {
            // (one that ends at a named block leads to the block's module, of which nothing is sure)
            Ok(_) => Ok((found.denotes.as_ref().or(found.ends_in.as_ref())).filter(below)),
            Err(why) if self.has_children => Err(why.words()),
            Err(_) => Ok(None),
        }
    }
}

fn brings_an_item(path: &UsePath, found: &Found) -> bool {
    path.groups > 0 && !found.all
}

/// Why a text is not formatted. `at`: what could not be followed.
fn stopped(at: &str, why: &str) -> String {
    format!(
        "lines are broken by the fixities of operators, which antt reads off the modules that `use` lines name. Mend what stops it at {at}: {why}"
    )
}

struct Reader<'r, 'm> {
    tree: Tree,
    resolve: &'r mut Resolve<'m>,
    /// every extension that the host has, enabled or not: a layout does not turn on which are
    natives: NativeSet,
    stack: StackBudget,
    said: TextMap<String, Rc<Said>>,
    /// it is not known which module the text in hand is
    astray: bool,
}

/// The operators that are in scope in `src`, the text of `module`, by its header and the prelude, less those that the text cannot be using. Of `natives` only the registry counts.
/// `Err`, in words for the text's writer: the text spells a part of an operator whose declaration cannot be found or read. Or it declares something, and one of its globs
/// cannot be followed to its end: any name may be a part of an operator from there. `src` may be newer than what `resolve` has for `module`, and counts in its place.
pub fn brought(
    module: &str,
    src: &str,
    resolve: &mut Resolve<'_>,
    natives: NativeSet,
    stack: StackBudget,
) -> Result<Vec<Operator>, String> {
    let text = std::sync::Arc::<str>::from(src).into();
    let resolve = &mut InHand::new(resolve, module, &text);
    brought_to((module, true), src, resolve, natives, stack)
}

/// [`brought`]. Unless `its_own`, `src` only stands where `module` does, whose children are those of its own text, and nothing is sure that is read off a file.
fn brought_to(
    (module, its_own): (&str, bool),
    src: &str,
    resolve: &mut Resolve<'_>,
    natives: NativeSet,
    stack: StackBudget,
) -> Result<Vec<Operator>, String> {
    // (a text that does not parse is the formatter's to refuse)
    let Ok((toks, cst)) = crate::parse_file_with(src, stack, &resolve.plugins()) else {
        return Ok(Vec::new());
    };
    let mut reader = Reader::new(resolve, natives, stack);
    reader.astray = !its_own;
    let (above, below) = (cst.uses(), cst.uses_in_the_body());
    let (from, to) = (above.len(), above.len() + below.len());
    let mut header = Header::with_the_leaves(src, &toks, &cst, &[above, below].concat());
    // (the header's paths don't go by what is brought below it, which counts as one block with no name)
    (header.paths[from..to].iter_mut()).for_each(|it| it.block = Some(String::new()));
    if its_own && reader.resolve.children_given(module).is_none() {
        reader.tree.seed(module, &header.mods);
    }
    let mut said = reader.said((module, false), header, (src, &toks, &cst));
    Rc::get_mut(&mut said).expect("just made").kept_as.clear();
    reader.said.insert(String::new(), Rc::clone(&said));
    if said.header.alone {
        return Ok(Vec::new());
    }
    let of_kind = |kind: TokKind| toks.toks.iter().filter(move |t| t.kind == kind);
    let names: TextSet<&str> = of_kind(TokKind::Name).map(|t| t.span.text(src)).collect();
    // (the names in a body of imported syntax are seen by its plug-in alone)
    let hides_names = of_kind(TokKind::SyntaxBody).next().is_some();
    let on_its_line = |path: &UsePath| {
        let at = path.places.last().map_or(0, |place| place.start);
        let (line, _) = crate::span::LineMap::new(src).line_col(src, at);
        match (path.whole.strip_suffix(".*")).filter(|_| path.local.is_empty()) {
            Some(module) => format!("the glob of `{module}` (line {line})"),
            None => format!("`{}` (line {line})", path.whole),
        }
    };
    let spelled = |part: &str| hides_names || names.contains(part);
    let mut all = reader.passed_on(Rc::clone(&said), &spelled, &on_its_line)?;
    all.extend(reader.behind_modules(&said, (src, &toks, &cst), &names));
    Ok(all)
}

/// [`brought`] for the terms of a host's text, into which the leaves of its `use` trees bring names ([`crate::plugin::use_tree_at`]). `module` is the one that the host fills from
/// that text. A leaf may name a record's field, `lib.M.{Record.◌op◌}`. The terms are not at hand, so every operator is looked for.
pub fn brought_by_leaves(
    module: &str,
    leaves: &[GuestUse],
    resolve: &mut Resolve<'_>,
    natives: NativeSet,
    stack: StackBudget,
) -> Result<Vec<Operator>, String> {
    let mut reader = Reader::new(resolve, natives, stack);
    let header = Header::of_items_among(leaves);
    let found = reader.tree.find_all(&header, module, reader.resolve);
    let said = Rc::new(Said {
        kept_as: String::new(),
        blocks: TextSet::default(),
        late: TextSet::default(),
        module: module.to_string(),
        has_children: false,
        unseen: false,
        own: TextMap::default(),
        declares: TextSet::default(),
        members: TextMap::default(),
        stated: TextMap::default(),
        header,
        found,
        heads: Heads::default(),
    });
    reader.passed_on(said, &|_| true, &|path| format!("`{}`", path.whole))
}

/// [`brought`] for the file at `path`, in the project that governs it. No `mod` line has to lead to the file, and one that lies outside the project's sources is read as
/// the root module's text is. With no project only the built-in modules can be read. `Err` also where the file's own project file, which names the edition, is refused.
pub fn of_file(
    path: &std::path::Path,
    src: &str,
    natives: NativeSet,
    stack: StackBudget,
) -> Result<Vec<Operator>, String> {
    Project::own_file_is_read(path)?;
    let alone = || brought_to(("Main", false), src, &mut NoModules, natives, stack);
    let project = match Project::locate(path) {
        Ok(Some(project)) => project,
        Ok(None) => return alone(),
        Err(why) => return alone().map_err(|_| stopped("the project file", &why)),
    };
    let own = (project.module_of(path)).filter(|module| project.usable_module(module).is_ok());
    let module = own.clone().unwrap_or(ModuleRef {
        library: 0,
        name: String::new(),
    });
    let name = project.name_of(&module);
    let mut modules = ProjectModules::new(project, module.library);
    if own.is_none() {
        return brought_to((&name, false), src, &mut modules, natives, stack);
    }
    // (it may have no file yet)
    if let Some(kept) = modules.kept() {
        kept.keeps_texts(true);
        kept.keep_text(&name, path, &src.into());
    }
    brought(&name, src, &mut modules, natives, stack)
}

/// The operators that a text declares for its module, sorted.
pub(crate) fn declared(src: &str, toks: &Tokens, cst: &Cst) -> Vec<Operator> {
    let (names, stated) = (cst.declares().into_iter(), stated(src, toks));
    let names = names.map(|name| toks.text(src, name));
    let own: TextSet<&str> = names.filter(|name| atoms::has_a_hole(name)).collect();
    let operator = |name: &str| (name.to_string(), stated.get(name).copied().flatten());
    own.into_sorted().map(operator).collect()
}

/// The names on the text's fixity lines. Of several lines for one name the outermost counts: a block may give one to a parameter of that name. None counts if they associate differently.
fn stated(src: &str, toks: &Tokens) -> TextMap<String, Option<Fixity>> {
    let mut outermost = TextMap::<&str, (usize, Fixity)>::default();
    let (mut depth, mut unsure) = (0, TextSet::default());
    for (k, pair) in toks.toks.windows(2).enumerate() {
        match (pair[0].kind, fixity(pair[0].kind, pair[1].kind)) {
            (TokKind::VOpen, _) => depth += 1,
            (TokKind::VClose, _) => depth -= 1,
            (_, Some(stated)) => {
                let names = (k as u32 + 2..).map(TokIx);
                for name in names.take_while(|t| toks.kind(*t) == TokKind::Name) {
                    let name = toks.text(src, name);
                    let found = outermost.entry(name).or_insert((depth, stated));
                    unsure.extend((found.1.assoc != stated.assoc).then_some(name));
                    if depth < found.0 {
                        *found = (depth, stated);
                    }
                }
            }
            _ => {}
        }
    }
    let sure = |name, it| (!unsure.contains(name)).then_some(it);
    (outermost.into_sorted())
        .map(|(name, found)| (name.to_string(), sure(name, found.1)))
        .collect()
}

fn blocks(src: &str, toks: &Tokens, cst: &Cst) -> TextSet<String> {
    TextSet::from_iter(cst.decls.iter().filter_map(|d| match d {
        Decl::Module { name, .. } => Some(toks.text(src, (*name)?).to_string()),
        _ => None,
    }))
}

fn members(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    own: &TextMap<String, Option<Fixity>>,
) -> TextMap<String, Option<Fixity>> {
    let stated = stated(src, toks);
    let at_the_top = cst.file.iter().map(|d| (*d, String::new()));
    let (mut found, mut work) = (TextMap::default(), Vec::from_iter(at_the_top));
    let text = |name: TokIx| toks.text(src, name);
    while let Some((d, block)) = work.pop() {
        let mut inside = |name: TokIx| {
            let fixity = stated.get(text(name)).copied().flatten();
            (!block.is_empty()).then(|| found.insert(format!("{block}{}", text(name)), fixity));
        };
        match cst.decl(d) {
            Decl::Marked { inner, .. } => work.push((*inner, block)),
            Decl::Module {
                name: Some(name),
                body,
                ..
            } => {
                let block = format!("{block}{}.", text(*name));
                work.extend(body.items.iter().map(|d| (*d, block.clone())));
            }
            Decl::Module { body, .. } | Decl::Mutual(body) => {
                work.extend(body.items.iter().map(|d| (*d, block.clone())))
            }
            Decl::Sig { name, .. } => inside(*name),
            Decl::Data(data) => {
                for con in &data.cons.items {
                    let ConDecl::Con { names, .. } = con else {
                        continue;
                    };
                    for name in names.iter().map(|name| text(*name)) {
                        let stated = own.get(name).or(stated.get(name)).copied().flatten();
                        found.extend(
                            (!block.is_empty()).then(|| (format!("{block}{name}"), stated)),
                        );
                        found.insert(format!("{block}{}.{name}", text(data.name)), stated);
                    }
                }
            }
            Decl::Record(record) => {
                let field = |name: TokIx| format!("{block}{}.{}", text(record.name), text(name));
                for item in &record.fields.items {
                    match item {
                        FieldDecl::Field { name, .. } => _ = found.entry(field(*name)).or_default(),
                        FieldDecl::Fixity(line) => {
                            let stated = fixity(toks.kind(line.kw), toks.kind(line.level));
                            found.extend(line.names.iter().map(|name| (field(*name), stated)));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    found
}

impl<'r, 'm> Reader<'r, 'm> {
    fn new(resolve: &'r mut Resolve<'m>, natives: NativeSet, stack: StackBudget) -> Self {
        let registry = natives.registry();
        Reader {
            tree: Tree::new(stack),
            resolve,
            natives: (registry.select(&registry.names().join(","))).unwrap_or_default(),
            stack,
            said: TextMap::default(),
            astray: false,
        }
    }

    /// Whether `path` may lead elsewhere from where the text is checked.
    fn may_stray(&self, path: &UsePath) -> bool {
        self.astray && antt_text::show::first_name(&path.whole) != PRIM_MODULE_NAME
    }

    fn said(
        &mut self,
        (module, built): (&str, bool),
        header: Header,
        (src, toks, cst): (&str, &Tokens, &Cst),
