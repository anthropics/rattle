








                errors.push(Error::in_file(file.location_id, range, message));
                let message = "a constructor can be passed on only under its declared name";
            continue;
            found.push((item.to_string(), span.start..span.end));
            if ordered.contains(&item) {
            let span = tokens.toks.get(alias.0 as usize)?.span;
            }
        // A module that was split off is a library below its root.
        // With no braces it names a module.
        for (item, range) in renames {
        if item != unescaped(tokens.text(text, alias)) {
        let item = whole.rsplit('.').next().unwrap_or_default();
        let name = format!("{}{JOINER}", library.name);
        let passes_on_an_item = leaf.public && !leaf.groups.is_empty();
        let renames = renames_in(&file.text, stack).unwrap_or_default();
        let Some(alias) = leaf.alias.filter(|_| passes_on_an_item) else {
        let whole = unescaped(&leaf.whole(text, &tokens));
        return Vec::new();
        used.iter().any(|it| name.starts_with(it))
        }
        }
        };
    errors
    for (_, file) in in_reach.flat_map(Library::files) {
    for leaf in file.uses().into_iter().chain(file.uses_in_the_body()) {
    if ordered.is_empty() {
    let definitions = modules().flat_map(|it| &it.definitions);
    let file = parse(text, &tokens, stack).ok()?;
    let in_reach = libraries.iter().filter(|library| {
    let modules = || libraries.iter().flat_map(|it| it.generated().into_values());
    let mut errors = Vec::new();
    let mut found = Vec::new();
    let ordered = BTreeSet::from_iter(ordered);
    let ordered = definitions.flat_map(Definition::constructors_of_several_fields);
    let tokens = layout(text, lex(text).ok()?).ok()?;
    let used = BTreeSet::from_iter(used.map(|it| it.names().join(JOINER) + JOINER));
    let used = modules().flat_map(|it| &it.used);
    Some(found)
    }
    }
    }
    });
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! reach may pass it on under another.
//! The order of a generated constructor's fields is checked by its name, so no file that a snippet can
/// An error for each `pub use` that renames an item with the name of such a constructor.
/// doesn't parse has none, and checking it says why.
/// Each item that the file passes on under another name, with the place of that name. A file that
fn renames_in(text: &str, stack: StackBudget) -> Option<Vec<(String, Range<u32>)>> {
pub(crate) fn renamed_constructors(libraries: &[Library], stack: StackBudget) -> Vec<Error> {
use antt_elab::layout::layout;
use antt_elab::parse::parse;
use antt_elab::token::lex;
use antt_terms::StackBudget;
use crate::library::Library;
use crate::module::Definition;
use crate::outline::unescaped;
use crate::project::JOINER;
use crate::report::Error;
use std::collections::BTreeSet;
use std::ops::Range;
}
}
