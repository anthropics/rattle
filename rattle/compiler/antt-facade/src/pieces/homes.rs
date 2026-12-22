


























            homes.insert(&module, listed);
            let (lines, table) = rest.split_once(TABLE)?;
            let (modules, lines) = (listed.modules.join(" "), &listed.lines);
            let (names, rest) = part.split_once('\n')?;
            let index = modules.partition_point(|it| it < module);
            let listed = Listed::of_lines(names.collect(), lines.into(), table.as_bytes().into());
            let module = names.next()?;
            let mut names = names.split(' ').map(String::from);
            let table = String::from_utf8_lossy(&listed.table);
            lines += &format!("{item} {index} {}\n", u8::from(*has_level) + u8::from(*has_level && kept.contains(item)));
            lines,
            modules,
            starts,
            table,
            text += &format!("{START}{module} {modules}\n{lines}{TABLE}{table}");
        (from.clone(), item.clone(), *has_level && takes_level)
        all.map(|it| passes::Table::Bytes(it.table.clone())).collect()
        for (item, (module, has_level)) in by_item {
        for (module, listed) in self.0.iter().filter(|it| keeps(it.0)) {
        for part in text.split(START).skip(1) {
        gives_its_levels: *has_level && is_kept(item),
        holder: holder.to_string(),
        item: Some(item.clone()),
        let (from, takes_level) = home.unwrap_or((module, true));
        let all = self.0.values();
        let by_item = all.iter().map(|(module, item, level)| (item, (module, level)));
        let by_item = BTreeMap::from_iter(by_item);
        let ends = lines.match_indices('\n').map(|(end, _)| end + 1);
        let found = self.starts.binary_search_by(|&it| words(it).next().cmp(&Some(item)));
        let home = self.of(module).and_then(|it| it.home_of(item));
        let listed = exports.iter().filter_map(|it| self.0.get(it));
        let module = self.modules.get(rest.next()?.parse::<usize>().ok()?)?;
        let modules = BTreeSet::from_iter(by_item.values().map(|it| it.0));
        let modules = Vec::from_iter(modules.into_iter().cloned());
        let mut homes = Homes::default();
        let mut lines = String::new();
        let mut rest = self.line_of(item)?;
        let mut starts = Vec::from_iter([0].into_iter().chain(ends));
        let mut text = String::new();
        let table = table_of(layered, all.iter(), |item| kept.contains(item));
        let words = |start: usize| self.lines[start..].split([' ', '\n']);
        Listed {
        listed.flat_map(Listed::libraries).map(String::from).collect()
        Listed::of_lines(modules, lines, table.into())
        module: module.clone(),
        private_to: None,
        self.0.extend(other.0);
        self.0.get(module)
        self.0.insert(module.to_string(), listed);
        self.0.keys()
        self.0.remove(module);
        self.line_of(item).is_some_and(|mut it| it.nth(1) == Some("2"))
        self.modules.iter().filter_map(|it| it.split('.').next())
        self.starts.len()
        Some((module, rest.next()? != "0"))
        Some(homes)
        Some(words(self.starts[found.ok()?]).skip(1))
        spelling: item.clone(),
        starts.pop();
        text
        unfoldable: true,
        }
        }
        }
        }
    !name.chars().any(|it| it.is_whitespace() || it.is_control())
    /// `kept` has the items that the module would declare itself if it weren't layered.
    /// A line for each item, in order: its name, its module's index, and 0 if it isn't given the level, or
    /// else 1, or 2 if the module would declare it.
    /// For each module, a line with its name and those of its items' modules, their lines and the table.
    /// The libraries that have its items.
    /// The module that has the item, and whether the layered one gives it the level.
    /// The same in antt's form, by which it names an item in a message without opening the module.
    /// The same line, from the item's home if it has one.
    /// The words of the item's line, after its name.
    /// What else has to be exported for later checks to find these modules' items.
    fn libraries(&self) -> impl Iterator<Item = &str> {
    fn line_of(&self, item: &str) -> Option<impl Iterator<Item = &str>> {
    fn of_lines(modules: Vec<String>, lines: String, table: Arc<[u8]>) -> Listed {
    holder: &str,
    is_kept: impl Fn(&str) -> bool,
    lines: impl Iterator<Item = &'a PassedOn>,
    lines: String,
    modules: Vec<String>,
    passes::table(lines.map(|(module, item, has_level)| passes::Row {
    pub(crate) fn count(&self) -> usize {
    pub(crate) fn decode(text: &str) -> Option<Homes> {
    pub(crate) fn encode(&self, keeps: impl Fn(&String) -> bool) -> String {
    pub(crate) fn extend(&mut self, other: Homes) {
    pub(crate) fn follow(&self, (module, item, has_level): &PassedOn) -> PassedOn {
    pub(crate) fn home_of(&self, item: &str) -> Option<(&String, bool)> {
    pub(crate) fn insert(&mut self, module: &str, listed: Listed) {
    pub(crate) fn libraries_behind(&self, exports: &BTreeSet<String>) -> Vec<String> {
    pub(crate) fn modules(&self) -> impl Iterator<Item = &String> {
    pub(crate) fn new(layered: &str, all: &[PassedOn], kept: &HashSet<String>) -> Listed {
    pub(crate) fn of(&self, module: &str) -> Option<&Listed> {
    pub(crate) fn remove(&mut self, module: &str) {
    pub(crate) fn tables(&self) -> Vec<passes::Table> {
    pub(crate) fn would_keep(&self, item: &str) -> bool {
    starts: Vec<usize>,
    table: Arc<[u8]>,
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
    }
    }
    }
    }
    }
    }))
#[derive(Default)]
) -> Vec<u8> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Says where each item of a layered module is declared, so that a later check needn't open that module.
/// antt's form of the lines by which `holder` passes items on. It goes by them only in messages.
/// Begins each module's text, and then its table, which has only names, digits, tabs and line ends.
/// By antt's name for the layered module.
/// One module's items. A check looks few of them up, so they stay as text.
/// Whether it has none of the characters at which the text is cut.
const TABLE: char = '\u{2}';
impl Homes {
impl Listed {
pub(crate) const START: char = '\u{1}';
pub(crate) fn can_be_listed(name: &str) -> bool {
pub(crate) fn table_of<'a>(
pub(crate) struct Homes(BTreeMap<String, Listed>);
pub(crate) struct Listed {
use antt_elab::passes;
use crate::pieces::PassedOn;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::HashSet;
use std::sync::Arc;
}
}
}
}
}
