















                            .insert(i.about, field)
                            .is_some_and(|other| other != field)
                            None => line,
                            Some(_) => line + antt_text::print::CUT_MARKER,
                        && fields
                        && let Some(field) = self.named(field)
                        .collect();
                        .filter_map(|name| self.declared(item(name)?))
                        .map(|(line, cut)| match cut {
                        _ => &mut at_their_use,
                        distinct.push(i);
                        InfoKind::Name => &mut names,
                        item(name).and_then(|g| declared(g, &mut texts))
                        of_two_fields.insert(i.about);
                        readings.push(i);
                        })
                    (!lines.is_empty()).then(|| texts.as_it_stands(lines.join("\n"), None))
                    .and_then(|field| declared(field, &mut texts)),
                    .map(|(text, cut)| texts.as_it_stands(text, cut))
                    // (`cut` speaks of a text's end: a line that is cut says so in words)
                    _ => here[to.0 as usize],
                    computed.extend(i.ty.split_once('\n').map(|(of, it)| ((i.about, of), it)));
                    declared => declared,
                    declared,
                    declared_computed: binder.and_then(|to| computed[to.0 as usize].flatten()),
                    field,
                    here: here[k],
                    here_computed: computed[k].flatten(),
                    i.add_reading(nodes.entry(i.about).or_default(), i);
                    if !distinct.iter().any(|r| r.ty == i.ty && r.cut == i.cut) {
                    if !readings.iter().any(|r| r.ty == i.ty && r.cut == i.cut) {
                    if let Some(Named::Item(field)) = i.names.first().map(|n| n.of)
                    item(name).and_then(|g| declared(g, &mut texts))
                    item(name).map(|g| self.color(g))
                    let lines: Vec<String> = (candidates.iter())
                    let readings = match i.kind {
                    let readings = readings.entry(i.about).or_default();
                    None
                    place: PlaceId(k as u32),
                    self.globals,
                    self.table,
                    Some(to)
                    Some(TokenKind::Binder) => Some(TokenKind::Variable),
                    Stands::Declared(Some(name)) => {
                    text.push_str(marker);
                    {
                    }
                    }
                    }
                    }
                    };
                && site.span.start == site.span.end);
                (at_their_use.get(&about).or_else(|| names.get(&about))).map(Vec::as_slice)
                ));
                .chain(built_in.map(named))
                .collect(),
                .copied(),
                .or_else(|| self.by_kernel.get(&KernelRef::Field(d)))
                .or_else(|| self.by_kernel.get(&KernelRef::Sealed(d)))
                // (`cut` speaks of the text's end: a reading that is cut and is not the last says so in words)
                // (a use of what the print itself binds or declares)
                // (of a record term's label the elaborator has recorded which field it names)
                // (which field a label names: it has no type)
                _ => None,
                About::Node(tree, node) => About::Head(tree, node),
                any.then(|| texts.as_it_stands(each(), None)),
                by_name.insert(name, g);
                for (_, i) in whole {
                if cut.is_some() {
                InfoKind::Checked | InfoKind::Synthesized => {
                InfoKind::Computed => {
                InfoKind::Name | InfoKind::HeadAtItsUse => {
                InfoKind::NormalForm
                InfoKind::Projection | InfoKind::Label => {
                let g = self.items.named(item)?;
                let mut distinct: Vec<&Info> = Vec::new();
                let Named::Item(item) = n.of else { return None };
                let whole = crate::session::whole_name_of(self.items.globals, self.items.table, g);
                other => other,
                p.declared_at = item(name).and_then(|g| self.declared_at(g));
                p.declared_at = self.declared_at(field);
                p.field = Some(crate::session::whole_name_of(
                print.places[k].kind = match print.places[to.0 as usize].kind {
                print.types.push(Typed {
                return None;
                return Some(both(&distinct, texts));
                self.declared(g)
                Some((n.at.start + by..n.at.end + by, Stands::Global(whole)))
                Stands::Bound => Some(TokenKind::Binder),
                Stands::Declared(None) => Some(TokenKind::Definition),
                Stands::Declared(None) | Stands::Bound | Stands::Module(_) | Stands::Written => {
                Stands::Declared(Some(name)) | Stands::Global(name) => {
                Stands::Declared(Some(name)) | Stands::Global(name) => {
                Stands::Label => (p.about.and_then(|about| fields.get(&about).copied()))
                Stands::Label => Some(TokenKind::Field),
                Stands::Local(_) | Stands::Written => None,
                Stands::Local(to) => match &print.places[to.0 as usize].stands {
                Stands::Local(to) if print.places[to.0 as usize].stands == Stands::Bound => {
                Stands::Module(_) => Some(TokenKind::Module),
                Stands::OneOf(_) => Some(TokenKind::Constructor),
                Stands::OneOf(candidates) => {
                text.push_str(" ∣ ");
                texts.readings(all),
                | InfoKind::NoNormalForm => {}
                | InfoKind::NormalFormButForProofs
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
                });
                },
                };
            (
            (of_the_name(head).or_else(|| of_the_name(about))).map(|all| both(all, texts))
            )
            *declared_of.entry(g).or_insert_with(|| {
            .filter(|p| p.stands == Stands::Label)
            .iter_mut()
            .map(|p| p.about.and_then(|about| here_of(about, &mut texts)).unzip())
            .places
            .unzip();
            // (a declaration that was refused may share its name with one that was admitted, which is the one that is meant)
            // (a record's field and a sealed constant are definitions to the kernel, and have rows of their own kinds)
            // (a tactic's account of its call is recorded as a node's type is, at the tactic's name)
            at: site.span,
            by_kernel,
            by_kernel.insert(row.kernel, g);
            by_name,
            crate::session::declared_as_admitted(globals, table, g, self.stack, self.whole)?;
            cut = i.cut;
            declaring: (modules.iter().copied().map(named))
            globals,
            if about == About::Place {
            if declared.is_some() || here[k].is_some() {
            if k > 0 {
            if let (Stands::Local(to), None) = (&print.places[k].stands, print.places[k].kind) {
            if let Some(&field) = label.and_then(|label| fields.get(&label)) {
            if let Some(whole) = nodes.get(&head).or_else(|| nodes.get(&about)) {
            if let Stands::Global(name) = &p.stands {
            if row.kernel != KernelRef::Unadmitted || !by_name.contains_key(&name) {
            item => self.by_kernel.get(&item).copied(),
            items: self,
            KernelRef::Def(d) => (self.by_kernel.get(&KernelRef::Def(d)))
            known: TextMap::default(),
            let any = all.iter().any(|i| its(i).is_some());
            let binder = match p.stands {
            let by = text.len() as u32;
            let declared = match &p.stands {
            let each = || Vec::from_iter(all.iter().map(|i| its(i).unwrap_or(&i.ty))).join(" ∣ ");
            let head = match about {
            let its = |i: &&Info| computed.get(&(i.about, &*i.ty)).copied();
            let label = (p.label.map(About::Name)).filter(|label| !of_two_fields.contains(label));
            let name = crate::session::whole_name_of(globals, table, g);
            let of_the_name = |about: About| {
            match i.kind {
            module: Arc::clone(self.declaring.get(&site.file).filter(|_| !past)?),
            modules: modules.into_iter().collect(),
            names.extend(i.names.iter().filter_map(|n| {
            None => format!("(prelude) {declared}"),
            p.kind = match &p.stands {
            return no;
            return;
            shown: Vec::new(),
            Some(module) => format!("({module}) {declared}"),
            stack,
            table,
            text.push_str(i.ty.strip_suffix(marker).unwrap_or(&i.ty));
            whole,
            || (crate::session::may_be_a_native_childs(site.file)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            })
            }));
            };
            };
            };
            };
            };
        // ([`Info::add_reading`]). A name keeps each distinct reading, in the order met, and so does a name that heads an
        // (A use of what the print itself declares is colored as the declaration is, and a use of a binder as a variable. It may
        // (in the editor's order: the node that the name is, the name's type at the use that it heads, the name's own entry)
        // (under a split of a face a label may name another field in each branch)
        // (what the kernel, the elaborator or a core text declares is placed past the end of its module's text)
        // (what the printer has colored stays: a level parameter, a projection's label, a part of an operator)
        // application, of its type at that use. (An editor keeps the same of a text: `ide.rs`.)
        // stand before it: a fixity line, a `where` function in its clause, a later member of a `mutual` block.)
        // What was recorded, by what it is about. A node that was recorded more than once keeps its last reading in each branch
        alike.push(self.shown.len() as u32);
        clippy::disallowed_methods,
        color_of(self.table.whether_it_waits_or_not(g).kind)
        for (g, row) in table.rows() {
        for (k, i) in all.iter().enumerate() {
        for (k, p) in print.places.iter().enumerate() {
        for i in recorded {
        for k in 0..print.places.len() {
        for p in &mut print.places {
        for p in print
        for p in print.places.iter_mut().filter(|p| p.kind.is_none()) {
        GlobalKind::Con { .. } => TokenKind::Constructor,
        GlobalKind::Def | GlobalKind::Lifted => TokenKind::Definition,
        GlobalKind::Field { .. } => TokenKind::Field,
        GlobalKind::Record => TokenKind::Record,
        GlobalKind::Set | GlobalKind::Bundle => TokenKind::Ruleset,
        GlobalKind::Sort => TokenKind::DataType,
        GlobalKind::Tactic(..) => TokenKind::Keyword,
        globals: &'s Globals,
        if let Some(&no) = alike.iter().find(|no| self.shown[**no as usize] == shown) {
        if recorded.is_empty() {
        Items {
        let (declared, cut) =
        let (globals, table) = (self.globals, self.table);
        let (here, computed): (Vec<_>, Vec<_>) = (print.places.iter())
        let (mut by_name, mut by_kernel) = (TextMap::default(), Map::default());
        let (mut text, mut names, mut cut) = (String::new(), Vec::new(), None);
        let alike = self.known.entry(shown.text.clone()).or_default();
        let both = |all: &[&Info], texts: &mut Texts<'_, '_>| {
        let built_in = crate::session::built_in_modules(globals.natives());
        let declared = match self.modules.get(&table.get(g).site.file) {
        let here_of = |about: About, texts: &mut Texts<'_, '_>| -> Option<(u32, Option<u32>)> {
        let item = |name: &Arc<str>| self.by_name.get(name).copied();
        let marker = antt_text::print::CUT_MARKER;
        let modules: Vec<_> = modules.collect();
        let mut at_their_use: Map<About, Vec<&Info>> = Map::default();
        let mut computed: Map<(About, &str), &str> = Map::default();
        let mut declared = |g: GlobalId, texts: &mut Texts<'_, '_>| {
        let mut declared_of: Map<GlobalId, Option<u32>> = Map::default();
        let mut fields: Map<About, GlobalId> = Map::default();
        let mut names: Map<About, Vec<&Info>> = Map::default();
        let mut nodes: Map<About, Vec<(Option<Run>, &Info)>> = Map::default();
        let mut of_two_fields: Set<About> = Set::default();
        let mut texts = Texts {
        let named = |(file, name): (FileId, &str)| (file, Arc::from(name));
        let names = Vec::new();
        let past = (site.file == PRIM_FILE && crate::session::builtin_text(site).is_none())
        let site = self.table.whether_it_waits_or_not(g).site;
        match item {
        modules: impl Iterator<Item = (FileId, &'s str)>,
        print.shown = texts.shown;
        reason = "read when the session is over, for a display: nothing that is saved goes by it"
        self.keep(Shown { text, names, cut })
        self.keep(Shown { text, names, cut })
        self.shown.len() as u32 - 1
        self.shown.push(shown);
        Some((declared, cut))
        Some(DeclaredAt {
        stack: antt_terms::StackBudget,
        table: &'s Table,
        whole: Option<crate::report::WholeTypes>,
        {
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
        })
        };
        };
        };
        };
        };
    #[expect(
    ) -> Items<'s> {
    )]
    /// [`crate::session::CheckOptions::whole_types`]
    /// [`Typed::declared`] of the item `g`, and the bound that stopped the text, if one did.
    /// `text`, in which no name is placed.
    /// against, computed to its head. For the label of a named argument: the type that its value was checked against.
    /// block `T` begins with the block's parameters; one line for each candidate of a constructor's name that several share. For a
    /// by its text, each of `shown` that has that text: two equal texts may name other items
    /// each module's name, by the file id that its sites carry
    /// Gives each place of `print` its color and the place of what it uses, and lays `recorded`, the types that were recorded of the printed groups, over the places.
    /// How an editor colors a name of the item `g`.
    /// if `text` is only a beginning: the bound at which it stops
    /// The computed forms of a variable's `declared` and of `here`, where they read otherwise ([`crate::session::CheckOptions::computed_types`]). No names are placed in them.
    /// The item that a printed type names.
    /// The readings `all` of one place, of which there is at least one, as one text: several are set apart by ` ∣ `.
    /// The type at this place, as it was elaborated there. For the label of a record term's field: the type that its value is checked
    /// those, and the built-in modules' names
    /// use of a variable: the type at its binder. For the label of a record term's field: what is declared of the field.
    /// What is declared of the name. For an item: `(Module) name : T`, from the item as the kernel admitted it, so under a `module _`
    /// where the text names an item, in its order: the bytes, and the item by its whole name ([`Stands::Global`])
    by_kernel: Map<KernelRef, GlobalId>,
    by_name: TextMap<Arc<str>, GlobalId>,
    declaring: Map<FileId, Arc<str>>,
    fn as_it_stands(&mut self, text: String, cut: Option<CutBy>) -> u32 {
    fn color(&self, g: GlobalId) -> TokenKind {
    fn declared(&self, g: GlobalId) -> Option<(String, Option<CutBy>)> {
    fn declared_at(&self, g: GlobalId) -> Option<DeclaredAt> {
    fn keep(&mut self, shown: Shown) -> u32 {
    fn named(&self, item: KernelRef) -> Option<GlobalId> {
    fn readings(&mut self, all: &[&Info]) -> u32 {
    globals: &'s Globals,
    items: &'i Items<'s>,
    known: TextMap<String, Vec<u32>>,
    match kind {
    modules: Map<FileId, &'s str>,
    pub cut: Option<CutBy>,
    pub declared: Option<u32>,
    pub declared_computed: Option<u32>,
    pub here: Option<u32>,
    pub here_computed: Option<u32>,
    pub names: Vec<(Range<u32>, Stands)>,
    pub place: PlaceId,
    pub text: String,
    pub(crate) fn lay_over(&self, print: &mut Printed, recorded: &[Info]) {
    pub(crate) fn new(
    shown: Vec<Shown>,
    stack: antt_terms::StackBudget,
    table: &'s Table,
    whole: Option<crate::report::WholeTypes>,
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! All this is worked out when the session is over ([`crate::session::print_modules`]), from its tables. It is for a display, like the
//! each place, and the two are joined by that. The print's text is not read.
//! groups that were printed: each record says which node or name of the tree it is about ([`About`]), the printer says the same of
//! print itself: nothing in antt goes by it.
//! The types at the places of a print, and the colors of its names. The types are those that the elaborator recorded while it checked the
/// A text that a hover shows. It names variables as a goal does at the place of the tree where it was recorded: as they were built, a hidden one primed; in a term that antt read
/// for the host, by the names that the host lent. The print may spell them otherwise.
/// How an editor colors a name of an item of this kind.
/// The texts of one print's types in the making, each kept once.
/// The types at one place of a print: each is a number in [`Printed::shown`].
/// What a session that is over knows of its items, for the prints that it made.
impl Texts<'_, '_> {
impl<'s> Items<'s> {
pub struct Shown {
pub struct Typed {
pub(crate) fn color_of(kind: GlobalKind) -> TokenKind {
pub(crate) struct Items<'s> {
struct Texts<'i, 's> {
use antt_ide::TokenKind;
use antt_terms::Globals;
use crate::ast::GlobalId;
use crate::elab::{About, Info, InfoKind, KernelRef, Named, Run, Table};
use crate::hash::{Map, Set, TextMap};
use crate::report::CutBy;
use crate::scope::{FileId, GlobalKind};
use crate::session::PRIM_FILE;
use std::ops::Range;
use std::sync::Arc;
use super::{DeclaredAt, PlaceId, Printed, Stands};
}
}
}
}
}
}
}
