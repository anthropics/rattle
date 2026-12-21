// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the modules of a library's dependencies that export a name which a file uses and does not have in scope, or asks of another module. It reads their texts, after a check that refused such a name.
//! (The file's own library is left out: a line to one of its modules could close a cycle. Not so where the module that was asked brings the name in itself.)

use super::{Held, Map, OfFiles, first_name, passed_on_beside};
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
use antt_terms::StackBudget;
use antt_text::atoms::{atoms, canonical};

/// The most `use` lines that one refusal gives.
const SHOWN: usize = 3;
/// [`exported`] skips a text of more bytes.
const LONGEST_TEXT: usize = 1 << 20;

/// A name that is missing, and what stands before its dot.
type Missed = (String, Option<String>);

/// What `message` misses. For a name in a term, `None` if the message says more, offers a name that is in scope or has the same letters, or the name looks like a variable's.
fn missed(message: &Message) -> Option<Missed> {
    let Matter::Scope(found) = message.matter()? else {
        return None;
    };
    match &**found {
        Finding::NotInScope { what } if matches!(what.why, Unbound::NothingMoreIsKnown) => {
            let name = canonical(what.name.spelled());
            let no_near_name = match &what.guess {
                Some(Guess::DidYouMean {
                    name: near, add, ..
                }) => add.is_some() && folded(near.spelled()) != folded(&name),
                guess => guess.is_none(),
            };
            (no_near_name && !crate::names::like_a_variable(&name) && what.option_of.is_none())
                .then(|| (name.into_owned(), None))
        }
        Finding::NoSuchName { refused, leaf, .. } => match &refused.why {
            WhyNot::NoSuchName { name, .. } if leaf.renamed.is_none() => Some((name.clone(), None)),
            _ => None,
        },
        Finding::NothingBeforeTheDotIsInScope { what }
            if matches!(what.further, Further::PerhapsABindersDot) =>
        {
            let [last, before] = [&what.last, &what.before].map(|it| canonical(it.spelled()));
            Some((last.into_owned(), Some(before.into_owned())))
        }
        _ => None,
    }
}

/// The module that `message` says keeps a name to itself, with that name; and, if a `use` line asked for it, the name that the line was to bring.
fn kept_back(message: &Message) -> Option<(Held, Option<String>)> {
    let Matter::Scope(found) = message.matter()? else {
        return None;
    };
    let (name, hint, brings) = match &**found {
        Finding::NoSuchName { leaf, hint, .. } => {
            let brings = leaf.renamed.as_ref().unwrap_or(&leaf.name);
            (&leaf.name, hint, Some(brings))
        }
        Finding::NoSuchNameBehindAModule { name, hint, .. } => (name, hint, None),
        _ => return None,
    };
    let Hint::PrivateTo { module } = &**hint.as_ref()? else {
        return None;
    };
    let plain = |it: &NamedItem| canonical(it.spelled()).into_owned();
    let held = (module.0.whole()?.to_string(), plain(name));
    Some((held, brings.map(plain)))
}

/// Whether [`tell_where_names_are`] may have something to say of `refusal`.
pub fn misses_a_name(refusal: &ElabError) -> bool {
    missed(&refusal.message).is_some() || kept_back(&refusal.message).is_some()
}

/// Whether `name` has several runs of small letters and digits, so that it may be meant in another case, or with other joints.
fn has_words(name: &str) -> bool {
    let words = name.split(|c: char| !c.is_lowercase() && !c.is_ascii_digit());
    words.filter(|word| !word.is_empty()).nth(1).is_some()
}

/// `name`, and those of its parts by which an operator is looked for: the first, and each that has no letter.
fn keys(name: &str) -> impl Iterator<Item = &str> {
    let parts = atoms(name).enumerate();
    let parts = parts.filter(|(k, part)| *k == 0 || !part.contains(char::is_alphabetic));
    parts.map(|it| it.1).chain([name])
}

/// A module's name, its text, and its refusals.
pub type Reported<'r> = (&'r str, &'r str, Vec<&'r mut ElabError>);

/// Adds to each refusal of a missing name in `modules` the `use` lines that would bring the name. `stack`: the calling thread's.
pub fn tell_where_names_are(project: &Project, stack: StackBudget, modules: Vec<Reported<'_>>) {
    let dependencies = |from: &str| {
        let own = project.library(first_name(from));
        let all = own.iter().flat_map(|it| &project.libraries[*it].deps);
        let all = (all.filter(|it| Some(**it) != own)).map(|it| &project.libraries[*it]);
        Vec::from_iter(
            all.filter(|it| it.src().is_some())
                .map(|it| it.name.clone()),
        )
    };
    let mut files = passed_on_beside(&[], project, Default::default());
    files.reader.through = Some(project.libraries.iter().map(|it| it.name.clone()).collect());
    files.reader.tree.stack = stack;
    let mut modules = modules;
    for it in &mut modules {
        tell_where_kept_names_are(&mut files, it, &dependencies(it.0), stack);
    }
    let refusals = modules.iter().flat_map(|it| &it.2);
    let wanted = TextSet::from_iter(refusals.filter_map(|e| Some(missed(&e.message)?.0)));
    if wanted.is_empty() {
        return;
    }
    let mut files = passed_on_beside(&[], project, Default::default());
    let mut named = Exported::default();
    let letters = wanted.sorted().filter(|it| has_words(it));
    let letters = TextSet::from_iter(letters.map(|it| format!(" {}", folded(it))));
    let mut each = |it: &ModuleText| exported(it, [&wanted, &letters], stack, &mut named);
    (modules.iter()).for_each(|it| files.read(&dependencies(it.0), stack, &mut each));
    (named.values_mut()).for_each(|items| items.sort_by(|a, b| a.0.cmp(&b.0)));
    let mut homes = Homes {
        named,
        files,
        stack,
        items: Map::default(),
    };
    for it in modules {
        let libraries = dependencies(it.0);
        homes.tell(it, &libraries);
    }
}

/// Adds the line for the item to each refusal of a name that the asked module only brings in for itself. It reads no module but those through which the name comes. Such a refusal
/// stays on the list only if the item's own module is out of reach, so that another may pass it on.
fn tell_where_kept_names_are(
    files: &mut OfFiles,
    (from, src, refusals): &mut Reported<'_>,
    libraries: &[String],
    stack: StackBudget,
) {
    let kept = |e: &&mut ElabError| kept_back(&e.message).is_some();
    let parsed = (refusals.iter().any(kept))
        .then(|| crate::parse_file_with(src, stack, &Default::default()).ok());
    let Some((toks, cst)) = parsed.flatten() else {
        return;
    };
    let OfFiles {
        reader, resolve, ..
    } = files;
    let scope = OwnScope::of_a_text(src, &toks, &cst, &[]).among(&resolve.mounts(from));
    let header = Header::of_cst(src, &toks, &cst);
    let has_a_glob = header.paths.iter().any(|it| it.whole.ends_with(".*"));
    let taken = |name: &str| {
        let is = |t| toks.text(src, t) == name;
        has_a_glob || scope.covers(name) || cst.binds(is) || cst.has_a_field(is)
    };
    // `Some(None)`: it stays on the list
    let mut line_for = |(held, brings): (Held, Option<String>)| {
        let meant = reader.meant((&held.0, &held.1), &held.0, true, resolve)?;
        let [(module, item)] = &meant[..] else {
            return None;
        };
        let library = first_name(module);
        let built_in = library == crate::session::PRIM_MODULE_NAME;
        let near = library == first_name(from) || libraries.iter().any(|it| it == library);
        let free = brings.is_some() || !taken(item);
        ((near || built_in) && module != from && free).then_some(())?;
        if !built_in {
            let reach = reader.tree.out_of_a_texts_reach(module, from, resolve);
            if *module == held.0 || reach.is_some() {
                return Some(None);
            }
            let text = resolve.read(module).ok()?;
            let (toks, cst) = crate::parse_file_with(&text.src, stack, &Default::default()).ok()?;
            let mut rows = exports::list(module, &text.src, &toks, &cst).into_iter();
            rows.find(|row| row.name == *item && !matches!(row.what, What::Field { .. }))?;
        }
        let mut line = Import::of(module, item);
        line.name_as = brings.clone().filter(|it| it != item);
        scope.spell(&mut line);
        line.behind_package |= has_a_glob;
        Some(Some(Added::ALibraryHasTheName {
            name: found::spelled(crate::names::written(item).into_owned()),
            respelled: true,
            on_a_line: brings.is_some(),
            lines: vec![line],
        }))
    };
    refusals.retain_mut(
        |refusal| match kept_back(&refusal.message).map(&mut line_for) {
            Some(Some(Some(added))) => {
                (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
                false
            }
            Some(None) => false,
            _ => true,
        },
    );
}

/// By wanted name, the items that have it among their [`keys`]. By a space and the [`folded`] form of a wanted name that [`has_words`], the items that fold to it.
type Exported = std::collections::BTreeMap<String, Vec<Held>>;

/// Whether `src` may export a name of which `is` holds. It goes by the word behind a `pub` and its marks, and by all words below a `pub data`; in doubt it says yes.
pub(crate) fn may_export(src: &str, is: impl Fn(&str) -> bool) -> bool {
    // (the column of the line of a `pub` that has no name yet, and that of a `pub data` whose constructors may follow)
    let (mut marked, mut data) = (None, None);
    let exports = |line: &str| {
        let code = line.trim_start_matches(' ');
        let at = line.len() - code.len();
        if code.is_empty() || code.starts_with("--") {
            return false;
        }
        let goes_on = code.starts_with(['}', ')', ']', '⦄', '!']);
        data = data.filter(|&column| at > column || goes_on);
        if marked.is_none() && data.is_none() && !code.contains("pub") {
            return false;
        }
        let cut = code.split(" --").next().filter(|_| !code.contains('"'));
        let code = cut.unwrap_or(code);
        let mut escaped = false;
        let parts = |c| {
            let was = std::mem::replace(&mut escaped, c != ESCAPE_CLOSE);
            escaped &= was || c == ESCAPE_OPEN;
            !(was || escaped || is_name_char(c))
        };
        let mut words = code.split(parts).filter(|it| !it.is_empty());
        let is = |word| is(&crate::names::spelled(word));
        code.contains("--")
            || code.matches(ESCAPE_OPEN).count() != code.matches(ESCAPE_CLOSE).count()
            || words.any(|word| match word {
                "pub" | "data" => {
                    marked = marked.filter(|it| *it < at).or(marked.map(|_| at));
                    marked = marked.or((word == "pub").then_some(at));
                    data = data.or(marked.filter(|_| word == "data"));
                    false
                }
