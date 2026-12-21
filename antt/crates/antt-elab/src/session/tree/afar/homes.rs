























                        && (before.iter()).all(|it| line(way).path.rsplit('.').next() == Some(it))
                        && (reader.tree.out_of_a_texts_reach(&way.holder, from, resolve)).is_none()
                    data = data.or(marked.filter(|_| word == "data"));
                    false
                    libraries.iter().any(|it| it == first_name(&way.holder))
                    lines,
                    marked = marked.filter(|it| *it < at).or(marked.map(|_| at));
                    marked = marked.or((word == "pub").then_some(at));
                    name: found::spelled(crate::names::written(&whole).into_owned()),
                    name: near, add, ..
                    None => Import::of(&way.module, &item.1).by_the_path(&way.path),
                    on_a_line: *on_a_line,
                    reader, resolve, ..
                    respelled: !keys(meant).any(|key| key == name),
                    return None;
                    return None;
                    Some(_) => Import::module(&down(&way.module)).by_the_path(&down(&way.path)),
                "pattern" | "instance" | "instances" => is(word),
                "pub" | "data" => {
                "unfoldable" | "abbrev" | "axiom" | "record" | "ruleset" | "unfolding" => false,
                (lines.iter_mut()).for_each(|line| line.behind_package |= has_a_glob);
                (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
                (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
                (text.name.clone(), row.name.clone()),
                *local == row.spelling && it.all && it.module.as_ref() == Ok(&item.0)
                .map(|it| it.name.clone()),
                .then(|| (name.into_owned(), None))
                _ => (marked.take().is_some() || data.is_some()) && is(word),
                continue;
                continue;
                continue;
                continue;
                false
                guess => guess.is_none(),
                if before.is_none() && own(meant) {
                if own(before.as_ref().unwrap_or(name)) {
                items.push(item);
                let (name, before) = missed;
                let found = self.lines_for(missed, (from, &imported), libraries, &scope);
                let known = self.known(&item, all);
                let meant = &found.first()?.1;
                let mut line = match before {
                let mut lines = Vec::from_iter(spelled_so.map(|(line, _)| line.clone()));
                let OfFiles {
                let own = |name: &str| !on_a_line && own(name);
                let path = format!("{}.{}", row.holder, row.spelling);
                let rank = (own != item.1, std::cmp::Reverse(shared), way.path.len());
                let shared = imported.iter().filter(|it| known.1.contains(it)).count();
                let spelled_so = found.iter().filter(|(_, it)| it == meant).take(SHOWN);
                let way = known.0.iter().find(|way| {
                let whole = (before.iter().map(|it| format!("{it}."))).collect::<String>() + meant;
                line
                parts.extend(atoms(meant).skip(1).map(str::to_string));
                return Some(None);
                scope.spell(&mut line);
                Some((rank, line(way), own.to_string()))
                Some(Added::ALibraryHasTheName {
                Some(Guess::DidYouMean {
                to.entry(key.to_string()).or_default(),
                ways.push(way(path, &row.module, &row.holder));
                ways.push(way(row.holder.clone(), &row.holder, &row.holder));
                }
                }
                }
                } = &mut self.files;
                })
                }) => add.is_some() && folded(near.spelled()) != folded(&name),
                })?;
                };
            !(was || escaped || is_name_char(c))
            (&leaf.name, hint, Some(brings))
            (no_near_name && !crate::names::like_a_variable(&name) && what.option_of.is_none())
            );
            // (a refused `use` line itself writes the name, so the file's own names do not rule it out)
            // (an operator's part does not stand behind a module's name)
            // (for an item of named blocks the line brings the innermost)
            // (the line that is advised for an operator also brings its later parts)
            // (the other ways want the lines of every module that passes something on)
            _ => None,
            _ => true,
            all.filter(|it| it.src().is_some())
            bound.borrow_mut().insert(toks.text(src, t));
            escaped &= was || c == ESCAPE_OPEN;
            false
            header.is_some_and(|it| reader.is_refused(&it, resolve))
            holder: holder.to_string(),
            if !items.contains(&item) {
            if *module == held.0 || reach.is_some() {
            if before.is_some() && folded(own) != folded(name) {
            if before.is_some() && innermost.is_some() && innermost != before.as_deref() {
            if let Some(added) = added {
            if matches!(what.further, Further::PerhapsABindersDot) =>
            if parts.contains(&key.0.0) {
            if row.item.as_ref() == Some(&item.1) {
            let (items, item) = (
            let (toks, cst) = crate::parse_file_with(&text.src, stack, &Default::default()).ok()?;
            let [last, before] = [&what.last, &what.before].map(|it| canonical(it.spelled()));
            let added = told.entry(key).or_insert_with_key(|(missed, on_a_line)| {
            let blocks = &item.1[..item.1.len() - own.len()];
            let brings = leaf.renamed.as_ref().unwrap_or(&leaf.name);
            let code = refusal.message.matter().map(|it| it.code());
            let direct = |(local, it): &(String, Found)| {
            let down = |to: &str| [to, ".", blocks].concat().trim_end_matches('.').to_string();
            let header = reader.tree.header_of(it, resolve).ok().flatten();
            let innermost = blocks.split('.').rfind(|it| !it.is_empty());
            let key = (missed, code == Some("module-has-no-such-name"));
            let line = |way: &Way| {
            let mut rows = exports::list(module, &text.src, &toks, &cst).into_iter();
            let name = canonical(what.name.spelled());
            let no_near_name = match &what.guess {
            let own = antt_text::names::bare(&item.1);
            let reach = reader.tree.out_of_a_texts_reach(module, from, resolve);
            let Some(missed) = missed(&refusal.message) else {
            let text = resolve.read(module).ok()?;
            let was = std::mem::replace(&mut escaped, c != ESCAPE_CLOSE);
            lines.extend([false, true].into_iter().find_map(|all| {
            lines: vec![line],
            module: module.to_string(),
            name: found::spelled(crate::names::written(item).into_owned()),
            names = (self.files).may_denote((&item.0, Some(&item.1)), |_| true);
            names.extend(self.files.may_denote((&item.0, None), |_| true));
            names.retain(|it| it.1 == item.1);
            on_a_line: brings.is_some(),
            path,
            reader, resolve, ..
            respelled: true,
            return false;
            return false;
            return known.clone();
            return None;
            return;
            return;
            rows.find(|row| row.name == *item && !matches!(row.what, What::Field { .. }))?;
            scope.covers(name) || bound.contains(name) || cst.has_a_field(|t| is(name, t))
            self.files.follow(&names, self.stack);
            self.files.take_the_lines();
            Some((last.into_owned(), Some(before.into_owned())))
            Some(None) => false,
            Some(Some(Some(added))) => {
            WhyNot::NoSuchName { name, .. } if leaf.renamed.is_none() => Some((name.clone(), None)),
            || !letters.is_empty() && letters.contains(&format!(" {}", folded(&name)))
            || code.matches(ESCAPE_OPEN).count() != code.matches(ESCAPE_CLOSE).count()
            || words.any(|word| match word {
            }
            }
            }
            }
            }
            }
            }
            }
            } else if row.item.is_none() && self.found_in(&row.holder).iter().any(direct) {
            })
            }));
            });
            };
            };
            };
            };
        &mut self,
        ((near || built_in) && module != from && free).then_some(())?;
        (from, imported): (&str, &[String]),
        (header.ok().flatten()).map_or(Vec::new(), |it| self.found(module, &it))
        (header.paths.iter().map(|it| it.local.clone()).zip(found)).collect()
        (name, before): &Missed,
        )
        .collect()
        .filter_map(|it| it.1.module.ok())
        .into_iter()
        .then(|| crate::parse_file_with(src, stack, &Default::default()).ok());
        // (what a glob brings may hide a library's name)
        _ => None,
        _ => return None,
        code.contains("--")
        cst.binds(|t| {
        data = data.filter(|&column| at > column || goes_on);
        files,
        Finding::NoSuchName { leaf, hint, .. } => {
        Finding::NoSuchName { refused, leaf, .. } => match &refused.why {
        Finding::NoSuchNameBehindAModule { name, hint, .. } => (name, hint, None),
        Finding::NothingBeforeTheDotIsInScope { what }
        Finding::NotInScope { what } if matches!(what.why, Unbound::NothingMoreIsKnown) => {
        for item in items.into_iter().flatten() {
        for key in keys.chain(letters.contains(&by_letters).then_some(&*by_letters)) {
        for refusal in refusals {
        for row in rows.cloned().collect::<Vec<_>>() {
        has_a_glob || scope.covers(name) || cst.binds(is) || cst.has_a_field(is)
        homes.tell(it, &libraries);
        if !built_in {
        if all {
        if code.is_empty() || code.starts_with("--") {
        if let Some(known) = self.items.get(&key) {
        if marked.is_none() && data.is_none() && !code.contains("pub") {
        if self.files.resolve.named_whole(from).is_err() {
        items: Map::default(),
        keys(&name).any(|it| wanted.contains(it))
        known
        let [(module, item)] = &meant[..] else {
        let all = (all.filter(|it| Some(**it) != own)).map(|it| &project.libraries[*it]);
        let all = own.iter().flat_map(|it| &project.libraries[*it].deps);
        let at = line.len() - code.len();
        let bound = bound.into_inner();
        let bound = std::cell::RefCell::new(TextSet::default());
        let built_in = library == crate::session::PRIM_MODULE_NAME;
        let by_letters = format!(" {}", folded(own));
        let by_letters = || self.named.get(&format!(" {}", folded(name)));
        let code = cut.unwrap_or(code);
        let code = line.trim_start_matches(' ');
        let cut = code.split(" --").next().filter(|_| !code.contains('"'));
        let found = (self.files.reader.tree).find_all(header, of, &mut self.files.resolve);
        let free = brings.is_some() || !taken(item);
        let goes_on = code.starts_with(['}', ')', ']', '⦄', '!']);
        let has_a_glob = header.paths.iter().any(|it| it.whole.ends_with(".*"));
        let header = (self.files.reader.tree).header_of(module, &mut self.files.resolve);
        let header = Header::of_cst(src, &toks, &cst);
        let imported = modules_of(self.found(from, &header));
        let is = |name: &str, t| toks.text(src, t) == name;
        let is = |t| toks.text(src, t) == name;
        let is = |word| is(&crate::names::spelled(word));
        let items = (self.named.get(name).or_else(by_letters)).cloned();
        let key = (item.clone(), all);
        let keys = keys(own).filter(|it| wanted.contains(*it));
        let known = Known::new((ways, modules_of(self.found_in(&item.0))));
        let libraries = dependencies(it.0);
        let library = first_name(module);
        let meant = reader.meant((&held.0, &held.1), &held.0, true, resolve)?;
        let mut escaped = false;
        let mut line = Import::of(module, item);
        let mut lines = Vec::new();
        let mut names = Vec::new();
        let mut parts = TextSet::default();
        let mut refused = |it: &str| {
        let mut told: Map<(Missed, bool), Option<Added>> = Map::default();
        let mut ways = vec![way(item.0.clone(), &item.0, &item.0)];
        let mut words = code.split(parts).filter(|it| !it.is_empty());
        let name = canonical(name);
        let near = library == first_name(from) || libraries.iter().any(|it| it == library);
        let OfFiles {
        let Ok((toks, cst)) = crate::parse_file_with(src, self.stack, &Default::default()) else {
        let own = antt_text::names::bare(&row.name);
        let own = project.library(first_name(from));
        let own = |name: &str| {
        let parts = |c| {
        let rows = self.files.rows(&names).filter(|row| row.module == item.0);
        let scope = OwnScope::of_a_text(src, &toks, &cst, &[]);
        let scope = scope.among(&self.files.resolve.mounts(from));
        let way = |path: String, module: &str, holder: &str| Way {
        libraries: &[String],
        line.behind_package |= has_a_glob;
        line.name_as = brings.clone().filter(|it| it != item);
        lines.dedup_by(|a, b| a.1 == b.1);
        lines.into_iter().map(|it| (it.1, it.2)).collect()
        lines.sort_by_key(|it| it.0);
        named,
        reader, resolve, ..
        return None;
        return None;
        return None;
        return;
        return;
        return;
        return;
        scope.spell(&mut line);
        scope: &OwnScope,
        self.items.insert(key, known.clone());
        Some(Some(Added::ALibraryHasTheName {
        stack,
        tell_where_kept_names_are(&mut files, it, &dependencies(it.0), stack);
        Vec::from_iter(
        ways.retain(|way| !refused(&way.module) && !refused(&way.holder));
        ways.sort_by_key(|way| (way.holder != item.0, way.path.len(), way.path.clone()));
        {
        |refusal| match kept_back(&refusal.message).map(&mut line_for) {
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
        } = &mut self.files;
        }))
        });
        },
        },
        };
        };
        };
        };
        };
        };
    (from, src, refusals): &mut Reported<'_>,
    (modules.iter()).for_each(|it| files.read(&dependencies(it.0), stack, &mut each));
    (named.values_mut()).for_each(|items| items.sort_by(|a, b| a.0.cmp(&b.0)));
    ) -> Vec<(Import, String)> {
    );
    // (the column of the line of a `pub` that has no name yet, and that of a `pub data` whose constructors may follow)
    // `Some(None)`: it stays on the list
    /// [`Homes::found`] of the header of `module`.
    /// A line for each item of `libraries` that has the name among its [`keys`], or else folds alike; each with the item's name. For a dotted name the line brings a module or a block that is
    /// named as what stands before the dot. Items outside blocks come first, and of those alike the ones whose module shares more of `imported`.
    /// the module that a text must be able to name to write the path
    /// the module that the path names
    /// The ways are by the item's module; and, with `all`, by one that passes the item on under its name, and by one that has a line which passes its module on by `mod` lines alone.
    /// what [`exported`] found
    /// what [`Homes::known`] found
    /// Where each path of `header`, the module `of`'s, leads, with the name that it brings.
    [wanted, letters]: [&TextSet<String>; 2],
    files.reader.through = Some(project.libraries.iter().map(|it| it.name.clone()).collect());
    files.reader.tree.stack = stack;
    files: &mut OfFiles,
    files: OfFiles,
    fn found(&mut self, of: &str, header: &Header) -> Vec<(String, Found)> {
    fn found_in(&mut self, module: &str) -> Vec<(String, Found)> {
    fn known(&mut self, item: &Held, all: bool) -> Known {
    fn lines_for(
    fn tell(&mut self, (from, src, refusals): Reported<'_>, libraries: &[String]) {
    for it in &mut modules {
    for it in modules {
    for row in rows.filter(|row| !matches!(row.what, What::Field { .. })) {
    found
    holder: String,
    if text.src.len() > LONGEST_TEXT || !may_export(&text.src, holds) {
    if wanted.is_empty() {
    items: Map<(Held, bool), Known>,
    let (mut marked, mut data) = (None, None);
    let (name, hint, brings) = match &**found {
    let dependencies = |from: &str| {
    let exports = |line: &str| {
    let has_a_glob = header.paths.iter().any(|it| it.whole.ends_with(".*"));
    let header = Header::of_cst(src, &toks, &cst);
    let held = (module.0.whole()?.to_string(), plain(name));
    let Hint::PrivateTo { module } = &**hint.as_ref()? else {
    let holds = |name: &str| {
    let kept = |e: &&mut ElabError| kept_back(&e.message).is_some();
    let letters = TextSet::from_iter(letters.map(|it| format!(" {}", folded(it))));
    let letters = wanted.sorted().filter(|it| has_words(it));
    let Matter::Scope(found) = message.matter()? else {
    let Matter::Scope(found) = message.matter()? else {
    let mut each = |it: &ModuleText| exported(it, [&wanted, &letters], stack, &mut named);
    let mut files = passed_on_beside(&[], project, Default::default());
    let mut files = passed_on_beside(&[], project, Default::default());
    let mut homes = Homes {
    let mut line_for = |(held, brings): (Held, Option<String>)| {
    let mut modules = modules;
    let mut named = Exported::default();
    let OfFiles {
    let Ok((toks, cst)) = crate::parse_file_with(&text.src, stack, &Default::default()) else {
    let parsed = (refusals.iter().any(kept))
    let parts = atoms(name).enumerate();
    let parts = parts.filter(|(k, part)| *k == 0 || !part.contains(char::is_alphabetic));
    let plain = |it: &NamedItem| canonical(it.spelled()).into_owned();
    let refusals = modules.iter().flat_map(|it| &it.2);
    let rows = exports::list(&text.name, &text.src, &toks, &cst).into_iter();
    let scope = OwnScope::of_a_text(src, &toks, &cst, &[]).among(&resolve.mounts(from));
    let Some((toks, cst)) = parsed.flatten() else {
    let taken = |name: &str| {
    let wanted = TextSet::from_iter(refusals.filter_map(|e| Some(missed(&e.message)?.0)));
    let words = name.split(|c: char| !c.is_lowercase() && !c.is_ascii_digit());
    libraries: &[String],
    match &**found {
    missed(&refusal.message).is_some() || kept_back(&refusal.message).is_some()
    module: String,
    named: Exported,
    parts.map(|it| it.1).chain([name])
    path: String,
    refusals.retain_mut(
    Some((held, brings.map(plain)))
    src.contains("-}") || src.lines().any(exports)
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    text: &ModuleText,
    to: &mut Exported,
    words.filter(|word| !word.is_empty()).nth(1).is_some()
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
    } = files;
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
    };
    };
) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (The file's own library is left out: a line to one of its modules could close a cycle. Not so where the module that was asked brings the name in itself.)
//! Finds the modules of a library's dependencies that export a name which a file uses and does not have in scope, or asks of another module. It reads their texts, after a check that refused such a name.
/// [`exported`] skips a text of more bytes.
/// `name`, and those of its parts by which an operator is looked for: the first, and each that has no letter.
/// A module's name, its text, and its refusals.
/// A name that is missing, and what stands before its dot.
/// A path by which a `use` line comes to an item.
/// Adds the line for the item to each refusal of a name that the asked module only brings in for itself. It reads no module but those through which the name comes. Such a refusal
/// Adds to each refusal of a missing name in `modules` the `use` lines that would bring the name. `stack`: the calling thread's.
/// Adds what `text` exports. `letters`: the keys that begin with a space.
/// An item's ways, and the modules that its module's `use` lines name. First the way by its own module, which loads the least, then the shortest.
/// By wanted name, the items that have it among their [`keys`]. By a space and the [`folded`] form of a wanted name that [`has_words`], the items that fold to it.
/// stays on the list only if the item's own module is out of reach, so that another may pass it on.
/// The module that `message` says keeps a name to itself, with that name; and, if a `use` line asked for it, the name that the line was to bring.
/// The most `use` lines that one refusal gives.
/// What `message` misses. For a name in a term, `None` if the message says more, offers a name that is in scope or has the same letters, or the name looks like a variable's.
/// Whether [`tell_where_names_are`] may have something to say of `refusal`.
/// Whether `name` has several runs of small letters and digits, so that it may be meant in another case, or with other joints.
/// Whether `src` may export a name of which `is` holds. It goes by the word behind a `pub` and its marks, and by all words below a `pub data`; in doubt it says yes.
const LONGEST_TEXT: usize = 1 << 20;
const SHOWN: usize = 3;
fn exported(
fn has_words(name: &str) -> bool {
fn kept_back(message: &Message) -> Option<(Held, Option<String>)> {
fn keys(name: &str) -> impl Iterator<Item = &str> {
fn missed(message: &Message) -> Option<Missed> {
fn modules_of(found: Vec<(String, Found)>) -> Vec<String> {
fn tell_where_kept_names_are(
impl Homes {
pub fn misses_a_name(refusal: &ElabError) -> bool {
pub fn tell_where_names_are(project: &Project, stack: StackBudget, modules: Vec<Reported<'_>>) {
pub type Reported<'r> = (&'r str, &'r str, Vec<&'r mut ElabError>);
pub(crate) fn may_export(src: &str, is: impl Fn(&str) -> bool) -> bool {
struct Homes {
struct Way {
type Exported = std::collections::BTreeMap<String, Vec<Held>>;
type Known = std::rc::Rc<(Vec<Way>, Vec<String>)>;
type Missed = (String, Option<String>);
use antt_terms::StackBudget;
use antt_text::atoms::{atoms, canonical};
use crate::elab::error::ElabError;
use crate::exports::{self, What};
use crate::hash::TextSet;
use crate::matter::scope::FurtherOfADottedName as Further;
use crate::matter::scope::{Finding, Guess, Hint, Unbound};
use crate::matter::{Added, Matter, NamedItem};
use crate::message::{Import, Message, OwnScope, WhyNot};
use crate::nearest::folded;
use crate::project::Project;
use crate::session::tree::{Found, Header};
use crate::session::{ModuleText, Modules, found};
use crate::token::{ESCAPE_CLOSE, ESCAPE_OPEN, is_name_char};
use super::{Held, Map, OfFiles, first_name, passed_on_beside};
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
