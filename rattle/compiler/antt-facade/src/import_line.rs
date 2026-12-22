




























                (&[][..], Some(application(&file[..start], &file[start..end])))
                *most = steps.max(*most);
                let [start, end] = ends.map(|it| tokens.span(it).end as usize);
                let ends = [applied.head(&tree), tree.expr_toks(applied.whole).1];
                let most = level.above.entry(tokens.text(file, *name).to_string());
                let most = most.or_default();
            (*leaves.first()?.groups.first()?, items)
            (leaf.path, Brings::Module(name_of(file, &tokens, leaf)?))
            Brings::Items(items) => items.iter().any(|(_, alias)| is_used(alias)),
            Brings::Module(alias) => is_used(alias),
            Brings::Nothing => true,
            cst::Level::Max(left, _, right) => pending.extend([(&**left, steps), (right, steps)]),
            cst::Level::Num(number) => level.constant = level.constant.max(plus(steps, *number)?),
            cst::Level::Paren { inner, .. } => pending.push((inner, steps)),
            cst::Level::Plus(inner, _, number) => pending.push((inner, plus(steps, *number)?)),
            cst::Level::Var(_) => return None,
            cst::Level::Var(name) if tokens.kind(*name) == TokKind::Name => {
            let alias = Name::read_to_bind(tokens.written(file, alias)).ok()?;
            let called = items.iter().filter(|(_, alias)| alias == first);
            let items = Brings::Items(items.collect::<Option<_>>()?);
            let items = leaves.iter().map(|it| read_item(file, &tokens, it));
            None => {
            return None;
            Some(alias.canonical().to_string())
            Some(levels) => (&levels[..], None),
            Vec::from_iter(called.map(|(item, _)| format!("{from}.{item}{rest}")))
            }
            }
        // It would reach a library by antt's own name for it, past every check of the path.
        [leaf] if leaf.groups.is_empty() => {
        _ => {
        brings,
        Brings::Items(items) => {
        Brings::Module(_) | Brings::Nothing => Vec::new(),
        Brings::Module(alias) if alias == first && !rest.is_empty() => vec![from + rest],
        column: 0,
        from,
        from.push(name);
        generics: Vec::new(),
        if name.contains(JOINER) {
        let is_used = |name: &String| parts(name).all(|it| words.contains(it));
        let text = text.to_string();
        level: String::new(),
        levels,
        location_id: NO_LOCATION,
        match &self.brings {
        match part {
        None => (&[][..], None),
        None => levels.iter().flat_map(|it| it.above.keys()).cloned().collect(),
        None => tokens.text(file, leaf.path).rsplit('.').next().map(unescaped),
        on_large_stack(move |stack| read_line(&text, stack))
        return Names(Vec::new());
        return Names(Vec::new());
        return None;
        return None;
        Some(alias) => {
        Some(applied) => match &applied.levels {
        Some(applied) if applied.rest.is_some() => return None,
        Some(terms) => free_words_in(&placed(terms), stack)?,
        terms,
        text: blank + APPLIED + arguments,
        words,
        }
        }
        }
        }
        }
        }
        }
        },
    " ".repeat(term.column as usize) + &term.text
    /// It is refused, since its library is an indirect dependency's.
    /// Otherwise `APPLIED` with all the arguments.
    /// Some of its items, each with its name in a snippet.
    /// The levels and the binders among those.
    /// The module itself, under this name.
    /// The text has to be one import, with no mark such as `pub`.
    /// What it gives to that module, if that is only levels.
    /// What the arguments name.
    blank.truncate(blank.len() - APPLIED.len());
    for name in unescaped(tokens.text(file, module)).split('.') {
    if leaf.syntax || leaf.glob(file, tokens) {
    Items(Vec<(String, String)>),
    let (first, rest) = path.split_at(path.find('.').unwrap_or(path.len()));
    let (levels, terms) = match &line.applied {
    let (module, brings) = match &leaves[..] {
    let (mut level, mut pending) = (Level::default(), vec![(whole, 0)]);
    let (plugins, whole) = (Plugins::default(), Span::new(0, text.len()));
    let [only] = tree.file[..] else { return None };
    let all = free.map(|it| it.head()).chain(matched.map(|it| &*it.name));
    let Decl::Use(line) = tree.decl(only) else {
    let free = names.mentioned.iter().filter(|it| it.binder.is_none());
    let from = line.from.names().join(".");
    let is_plain = leaf.groups.len() == 1 && tokens.kind(leaf.path) == TokKind::Name;
    let item = is_plain.then(|| tokens.text(file, leaf.path).to_string())?;
    let leaves = tree.uses();
    let levels = levels.iter().map(|it| read_level(file, &tokens, it));
    let levels: Vec<Level> = levels.collect::<Option<_>>()?;
    let matched = names.bound.iter().filter(|it| it.in_pattern);
    let mut blank = before.replace(|it| it != '\n', " ");
    let mut from = Path::default();
    let mut names = vec![line.from.names().join("."), terms];
    let names = names_in_term(text, whole, &[], Guests::new(&plugins, stack)).ok()?;
    let plus = |steps: u32, number| steps.checked_add(tokens.text(file, number).parse().ok()?);
    let Some(line) = Line::read(import) else {
    let Some(line) = Line::read(text) else {
    let terms = line.terms.map(|it| it.text).unwrap_or_default();
    let text = placed(term);
    let tokens = layout(file, lex(file).ok()?).ok()?;
    let tree = parse(file, &tokens, stack).ok()?;
    let words = match &terms {
    match leaf.alias {
    Module(String),
    name.split(HOLE).filter(|it| !it.is_empty())
    Names(match &line.brings {
    Names(names)
    names.extend(line.words);
    Nothing,
    on_large_stack(move |stack| free_words_in(&text, stack))
    pub(crate) above: BTreeMap<String, u32>,
    pub(crate) brings: Brings,
    pub(crate) constant: u32,
    pub(crate) fn may_be_used_by(&self, words: &Words) -> bool {
    pub(crate) fn read(text: &str) -> Option<Line> {
    pub(crate) from: Path,
    pub(crate) generics: Vec<String>,
    pub(crate) levels: Vec<Level>,
    pub(crate) terms: Option<Snippet>,
    pub(crate) words: Words,
    Snippet {
    Some((item, name_of(file, tokens, leaf)?))
    Some(all.flat_map(parts).map(String::from).collect())
    Some(level)
    Some(Line {
    while let Some((part, steps)) = pending.pop() {
    }
    }
    }
    }
    }
    }
    }
    })
    })
    };
    };
    };
    };
    };
    };
#[derive(Clone, Default, Hash)]
#[derive(Clone, Hash)]
#[derive(Clone, Hash)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What an author's import says, from antt's parser alone.
/// An import's module, the text of its `terms`, and each of its `words`. Any other text has no names.
/// Blanks all that is before the arguments, and ends it in `APPLIED`. So they keep their lines and columns.
/// should spell out each one.
/// that has a path.
/// The greatest of a constant, and of some steps above each of these levels.
/// The parts of each name that a term takes from the scope around it. Any name in a pattern may be one.
/// The words of an operator, or else just the name.
/// What a snippet calls it. There is no glob, since an antt name can be almost any token, and the author
/// What a snippet's path stands for, if an import brings its first name.
/// What stands for the module, before its arguments. No import can have such a name, and it fits on any line
/// Where an operator takes an argument.
fn application(before: &str, arguments: &str) -> Snippet {
fn free_words_in(text: &str, stack: StackBudget) -> Option<Words> {
fn name_of(file: &str, tokens: &Tokens, leaf: &UseLeaf) -> Option<String> {
fn placed(term: &Snippet) -> String {
fn read_item(file: &str, tokens: &Tokens, leaf: &UseLeaf) -> Option<(String, String)> {
fn read_level(file: &str, tokens: &Tokens, whole: &cst::Level) -> Option<Level> {
fn read_line(file: &str, stack: StackBudget) -> Option<Line> {
impl Line {
pub fn names_in_import(text: &str) -> Names {
pub fn whole_paths(import: &str, path: &str) -> Names {
pub(crate) const APPLIED: &str = "M-";
pub(crate) const HOLE: char = '◌';
pub(crate) enum Brings {
pub(crate) fn free_words(term: &Snippet) -> Option<Words> {
pub(crate) fn parts(name: &str) -> impl Iterator<Item = &str> {
pub(crate) struct Level {
pub(crate) struct Line {
pub(crate) type Words = BTreeSet<String>;
use antt_elab::cst::Decl;
use antt_elab::cst::UseLeaf;
use antt_elab::cst;
use antt_elab::layout::layout;
use antt_elab::names::Name;
use antt_elab::parse::parse;
use antt_elab::plugin::names_in_term;
use antt_elab::plugin::Plugins;
use antt_elab::span::Span;
use antt_elab::token::Guests;
use antt_elab::token::lex;
use antt_elab::token::Tokens;
use antt_elab::token::TokKind;
use antt_terms::StackBudget;
use crate::outline::Names;
use crate::outline::unescaped;
use crate::project::JOINER;
use crate::project::Path;
use crate::report::NO_LOCATION;
use crate::stacks::on_large_stack;
use crate::term::Snippet;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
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
