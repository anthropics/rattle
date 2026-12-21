











                    && !matches!(row.kind, GlobalKind::Field { .. } | GlobalKind::Lifted)
                    && row.site.span.text(text) == crate::names::shown(&row.name)
                    (it.span.start, it.span.end) = (it.span.start + by, it.span.end + by);
                    it.items.clear();
                    |(it, public)| crate::session::Child::new(toks.text(&m.src, it), public);
                (format!("{name} : {}", it.ty.glued), names)
                (row.site.file == kept.file && seen.shown.contains_key(&kept.site(*g)))
                .filter(|_| !outside || name.contains('.'));
                .filter(|it| shows && !it.contains('.'));
                .name
                .of_a_block(name, offset)
                .strip_prefix(&path)
                declared,
                declared,
                for it in &mut names {
                kind: crate::print::color_of(kept.table.whether_it_waits_or_not(g).kind),
                kind: TokenKind::Field,
                let (toks, cst) = crate::parse_file_with(&m.src, kept.stack, &kept.plugins).ok()?;
                let blocks = row.module.blocks.iter().map(|it| it.2 as usize).sum();
                let by = (name.len() + " : ".len()) as u32;
                let child =
                let mut names = self.names_shown(offset, &it.ty.glued);
                let row = kept.table.whether_it_waits_or_not(g);
                module(at.text(text), site.clone())
                name,
                name: crate::names::shown(&crate::names::spelled(name)).into_owned(),
                return of_a_type;
                row.telescope.iter().skip(blocks).all(Option::is_some)
                site: None,
                site: self.site_of(kept, g),
                Some(cst.mods().into_iter().map(child).collect())
                }
            && let Ok((here, mut resolve)) = found
            (declared.iter_mut().flat_map(|it| &mut it.1)).for_each(|it| it.items.clear());
            (entered.as_ref().unwrap_or(seen)).members_of_a_type(name, offset)
            (items.into_iter()).any(|g| matches!(kernel(g), crate::elab::KernelRef::Waiting(_)))
            (kept.modules.iter()).find(|m| it.item.is_none() && m.file == it.site.file)
            (passed_on.iter()).map(|(name, it)| module(name, seen.def_site(it.site.into()))),
            .all(|it| block(it).is_some_and(|it| it.2))
            .any(|it| it.0 == name || it.0 == first && it.1 == TokenKind::Variable);
            .file;
            .filter(|_| !name.contains('.'))?
            .filter(|_| self.may_have_fields(kept, name, offset));
            .filter_map(|(name, it)| Some((*name, it.item?)));
            .filter_map(|it| Some((it.spelling.strip_prefix(name)?.strip_prefix('.')?, it)));
            .find_map(brought)
            .header
            .into_iter()
            .iter()
            .iter()
            .map(|(of, it)| format!("from {of} use {} as {alias}\n", crate::names::in_a_list(it)));
            .map(|it| it + text)
            .ok_or(none)
            .site
            .then_some(())?;
            // (the header's table has the text's outermost blocks as they are at its end)
            _ => false,
            _ => kept.record_meant(g),
            all.extend(seen.map(|it| module(&crate::names::shown(&it.name), None)));
            analyze_in(path.as_ref(), text, options, resolver, (by, true, None))
            by_a_line.and_then(|it| it.item.and_then(|_| of_a_type((text, seen), name, offset)))
            GlobalKind::Con { sort } => sort == owner,
            GlobalKind::Field { record, public, .. } => record == owner && (public || sees_all),
            GlobalKind::Sort => Some(g),
            it.kind == TokenKind::OperatorPart && head.is_none_or(|head| head.items != it.items)
            let (mut options, by) = (self.options.clone(), self.enablers.as_ref());
            let at = (word.as_ptr() as usize - ty.as_ptr() as usize) as u32;
            let blocks = blocks.filter(|it| !it.contains('.'));
            let blocks = blocks.map(|it| module(&crate::names::shown(it), None));
            let blocks = seen.blocks.iter().filter_map(|it| it.1.strip_suffix('.'));
            let blocks = std::collections::BTreeSet::from_iter(blocks).into_iter();
            let child = |(at, site): &(crate::span::Span, Option<DefSite>)| {
            let children = resolve.children_given(&m.name).or_else(declared);
            let declared = typed.map(|it| {
            let declared = || {
            let enter = || (used().filter(has_entered)).unwrap_or_else(|| kept_as(text, true));
            let entered = seen.waits(name, offset).then(enter);
            let has_entered = |it: &SurfaceAnalysis| !it.waits(name, offset);
            let items = seen.members(kept, own.map(|(g, row)| (&*row.name, g)));
            let items = self.items(kept, name, Among::Here(offset));
            let items = self.items(kept, name, Among::Here(offset));
            let kernel = |g| kept.table.whether_it_waits_or_not(g).kernel;
            let modules = seen.children.iter().map(child).chain(blocks);
            let mut declared = self.declared(ItemShown(g));
            let name = crate::names::shown(&path[path.len() - 1]).into_owned();
            let name = row
            let near = seen
            let of_a_type = of_a_type((text, seen), name, offset);
            let others = (of_a_type.into_iter().flatten()).filter(|it| !its.contains(it));
            let outside = crate::ide::block_at(&seen.blocks, offset).is_none();
            let own = kept.table.rows().filter(|(g, row)| {
            let resolver = (self.resolver.as_deref(), self.held.as_deref());
            let seen = children.iter().flatten().filter(|it| it.public || sees_all);
            let sees_all = ModuleExports::seen_whole_from(&m.name, &here);
            let shows = row.site.file == kept.file && (inside || !row.private);
            let Some(its) = near.or_else(|| self.behind(path, seen, name)) else {
            let takes_nothing = |g| {
            let typed = record.fields.iter().find(|it| it.labels == *path);
            let used = || Some(kept_of(&using(text, name, offset as usize)));
            Member {
            Member {
            names.iter().find(|it| it.span.start == at)
            options.session_wanted |= whole;
            return Err(none);
            return items.into_iter().all(takes_nothing);
            return Ok(all);
            return Ok(its);
            return Ok(modules.chain(items).collect());
            Some((name?, g))
            Some(Vec::from_iter(others).into_iter().chain(its).collect())
            |path: &&Vec<String>| (path.split_last()).is_some_and(|it| it.1.join(".") == labels);
            || of((text, seen), name, offset).or_else(|| seen.fields_in_the_goal(name, offset));
            }
            }
            });
            });
            };
            };
            };
            };
        !words.iter().any(joins) && head.is_none_or(|it| it.kind != TokenKind::Variable)
        &self,
        &self,
        (path, text): (&str, &str),
        );
        // (an added `use` line brings `name` in: as a module, then as an item)
        // (an item of the cache enters when a declaration uses it; if the check stops short of that, all is loaded)
        // (what a line of a named block around brings under the name hides the header's)
        all.extend(
        all.extend(seen.members(kept, items.filter(|it| !it.0.contains('@'))));
        declared: None,
        if let Some(all) = (is_offered && module.is_none()).then(offered).flatten() {
        if let Some(its) =
        if let Some(m) = kept.modules.iter().find(|m| m.file == file)
        if name.contains(char::is_whitespace) {
        if name.is_empty() {
        items.into_iter().map(member).collect()
        items.sort_by_key(|it| kept.table.whether_it_waits_or_not(it.1).site);
        items: impl Iterator<Item = (&'n str, GlobalId)>,
        kept: &Kept,
        kind: TokenKind::Module,
        let (_, found) = located(path.as_ref(), kept.stack, self.resolver.as_deref());
        let (among, at) = (Among::Here(offset), crate::span::Span::new(0, name.len()));
        let (items, passed_on): (Vec<_>, Vec<_>) = rows.partition(|it| it.1.item.is_some());
        let (kept, inside) = (self.kept.as_ref()?, around.starts_with(&path));
        let (ty, names) = ty.map_or(("", Vec::new()), |it| (it, self.names_shown(offset, it)));
        let (variable, labels) = name.split_once('.')?;
        let a_type = |g: GlobalId| match row(g).kind {
        let again = seen.kept.is_none().then(|| kept_of(text));
        let alias = fresh("it", &|name| taken.iter().all(|it| it.0 != name));
        let all = Vec::from_iter(record.paths.iter().filter(is_below).map(member));
        let around = crate::ide::block_at(&self.blocks, offset).map_or("", |it| &it.1);
        let block = |path: &str| self.blocks.iter().find(|it| it.1 == path);
        let brought = |line: String| of((&line, &kept_of(&line)), &alias, 0);
        let by_a_line = seen.by_a_line(&crate::names::spelled(name), offset);
        let file = (kept.header.iter().find(is_it))
        let first = name.split('.').next().unwrap_or_default();
        let head = words.first().and_then(named);
        let is_a_variable = self.variable(name, offset).is_some();
        let is_anothers = |it: &NameShown| {
        let is_below =
        let is_it = |it: &&crate::scope::Brought| it.item.is_none() && it.spelling == name;
        let is_offered = (seen.names_at(offset).iter().chain(&taken))
        let is_offered = is_offered || seen.of_a_block(name, offset).is_some();
        let item = (name.rsplit_once('.'))
        let items = items
        let its = kept.table.rows().filter(|(_, it)| match it.kind {
        let its = |it: &crate::scope::Resolution| {
        let its_type = (self.path(kept, (name, at), among, &mut Vec::new()))
        let itself = || self.items(kept, name, among).into_iter().find_map(a_type);
        let joins = |it: &&str| ["→", "×"].contains(it) || named(it).is_some_and(is_anothers);
        let kept = (seen.kept.as_ref().filter(|it| !it.header.is_empty())).ok_or(stopped)?;
        let kept = seen.kept.as_ref()?;
        let kept = self.kept.as_ref()?;
        let kept_as = |text: &str, whole: bool| {
        let kept_of = |text: &str| kept_as(text, false);
        let lines = [format!("use {name} as {alias}\n")].into_iter().chain(item);
        let member = |(name, g): (&str, GlobalId)| {
        let member = |path: &Vec<String>| {
        let module = by_a_line.and_then(its).map(|m| &*m.name);
        let mut all = Vec::new();
        let mut items = Vec::from_iter(items);
        let mut outside = paths_in(&path).filter(|it| !around.starts_with(it)).skip(1);
        let mut paths = paths_in(around).rev().map(|it| format!("{it}{name}."));
        let name = crate::names::spelled(name);
        let name = crate::names::spelled(name);
        let name = module.unwrap_or(name);
        let named = its.filter_map(|(g, it)| Some((it.name.rsplit('.').next()?, g)));
        let named = |word: &&str| {
        let none = format!("`{name}` isn't a module, a data type, a record or a record value here");
        let of = |(text, seen): (&str, &SurfaceAnalysis), name: &str, offset: u32| {
        let of_a_type = |(text, seen): (&str, &SurfaceAnalysis), name: &str, offset: u32| {
        let offered =
        let own = kept.table.rows().filter_map(|(g, row)| {
        let owner = its_type.or_else(|| itself().filter(|_| !is_a_variable))?;
        let path = paths.find(|it| block(it).is_some())?;
        let record = records.iter().find(|it| it.variable == variable)?;
        let records = &self.hole_at(offset)?.1.first()?.records;
        let row = |g: GlobalId| kept.table.whether_it_waits_or_not(g);
        let rows = kept
        let seen = again.as_ref().unwrap_or(seen);
        let sees_all = row(owner).site.file == kept.file;
        let Some((_, ty)) = self.variable(name, offset) else {
        let stopped = "antt stopped at an error in this file. Fix that first";
        let taken = seen.names_at(text.len() as u32);
        let words = parts(ty, " ");
        lines
        name: &str,
        name: name.to_owned(),
        offset: u32,
        outside
        seen: &SurfaceAnalysis,
        self.kept.as_ref().is_some_and(|kept| {
        site,
        Some(all)
        Some(all).filter(|it| !it.is_empty())
        Some(self.members(kept, named))
        Some(self.members(kept, own))
        use antt_text::show::paths_in;
        {
        {
        }
        }
        }
        }
        }
        })
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Result<Vec<Member>, String> {
    ) -> Vec<Member> {
    /// [`SurfaceAnalysis::declared`] with `items` left empty, or the type that a goal shows; `None` for a module, and where no type is at hand
    /// `Err`: why there are none, in words.
    /// as it is written after the dot
    /// asks what the text itself declares. `seen` is this front end's analysis of `text`. It costs a check if that has not kept its session, one for an item of the cache that the text doesn't use (two, the second with all imports loaded, if the text stops at an error), and one or two for a path that no `use` line brings.
    /// False if `name` is a variable whose type is a function, a product, a variable or the application of an operator that doesn't stand first, or an item with an explicit argument of its own.
    /// In the order of their declarations.
    /// The constructors or fields of the type that `name` is, or of the record type that it has.
    /// The fields that the goal at `offset` lists below `name`, a variable's projection whose type only computes to a record.
    /// The members of the module that the header of `seen`'s text names `name`.
    /// The members of what `name` means at `offset`: of a data type its constructors, of a declared record or a value of one its fields, of a module the names that this text sees, its modules first. An empty `name`
    /// What the text's named block `name` declares and shows at `offset`.
    /// Whether `name` is an item that has not entered the session.
    fn behind(&self, path: &str, seen: &SurfaceAnalysis, name: &str) -> Option<Vec<Member>> {
    fn fields_in_the_goal(&self, name: &str, offset: u32) -> Option<Vec<Member>> {
    fn may_have_fields(&self, kept: &Kept, name: &str, offset: u32) -> bool {
    fn members<'n>(
    fn members_of_a_type(&self, name: &str, offset: u32) -> Option<Vec<Member>> {
    fn of_a_block(&self, name: &str, offset: u32) -> Option<Vec<Member>> {
    fn waits(&self, name: &str, offset: u32) -> bool {
    Member {
    pub declared: Option<(String, Vec<NameShown>)>,
    pub fn contents(
    pub kind: TokenKind,
    pub name: String,
    pub site: Option<DefSite>,
    Surface, SurfaceAnalysis, analyze_in, located, normal::using, refine::parts, split::fresh,
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The members of a module, a type or a record value.
/// A name that a module has, a constructor of a data type or a field of a record.
fn module(name: &str, site: Option<DefSite>) -> Member {
impl Surface {
impl SurfaceAnalysis {
pub struct Member {
use antt_ide::{DefSite, TokenKind};
use crate::ast::GlobalId;
use crate::ide::{
use crate::scope::{GlobalKind, ModuleExports};
use super::{Among, ItemShown, Kept, NameShown};
}
}
}
}
};
