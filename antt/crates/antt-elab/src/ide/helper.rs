























                        "part of the type is undetermined or too long to write out: `{ty}`"
                        "the call needs `{name}`, which isn't in scope here. Name it on the left of `=` first"
                    ));
                    ));
                    break;
                    is_an_instance: false,
                    mark = "pub ";
                    name: it.name.clone(),
                    passed: None,
                    return Err(format!(
                    return Err(format!(
                    return Ok(Helper { signature, call });
                    span: antt_ide::Span::new(above.end, above.end),
                    text: format!("{signature}\n{margin}{name} = ?\n\n{margin}"),
                    ty,
                (self.binders[k].passed, any) = (Some(name), true);
                _ => format!("{arrow}{ty} → "),
                _ => Vec::new(),
                _ if is_named => format!("({name} : {ty}) "),
                _ if parts(ty, " → ").len() > 1 => format!("{arrow}({ty}) → "),
                all = all + &term[end..at] + &whole(new);
                bound.map_or(name.to_owned(), |it| format!("({name} ≥ {it})")),
                continue;
                depth += i32::from(c == '(') - i32::from(c == ')');
                depth < 0 || c == '}'
                end = at + name.len();
                Finding::ArgumentThatIsNeverInferred { argument, .. } => vec![argument],
                format!("{} ↦ {}", it.face, made.plain(term))
                if !self.entry(&name).is_some_and(|it| it.in_scope) {
                if !super::solve::is_whole(&ty) {
                if made.passes(&open)? {
                is_an_instance: false,
                let call = Vec::from_iter([*name].into_iter().chain(passed)).join(" ");
                let called = format!("({call})");
                let checked = self.check_with((path, text), &mut edits, true)?;
                let declared = Edit {
                let Err((refused, open)) = fits(&checked, name, &written, &first) else {
                let margin = &plain[above.clone()];
                let mut edits = vec![declared, Edit { span, text: called }];
                let passed = made.binders.iter().filter_map(|it| it.passed.as_deref());
                let signature = format!("{mark}{name}{} : {ty}", level_head(&levels(), &ty));
                let term = it.term.as_ref().map_or("?", |it| &it.glued);
                let to = (made.binders[..k].iter().rposition(holds)).map_or(0, |it| it + 1);
                let ty = made.written();
                let ty = self.type_of(&it.name).ok_or_else(|| too_long(&it.name))?;
                let value = Some(made.plain(&value.glued)).filter(|it| it.len() <= LONGEST);
                let value = value.unwrap_or("…".to_owned());
                let written = with_edits(text, &edits).1;
                made.binders[to..=k].rotate_right(1);
                made.spelled_out.push((&it.name, value));
                name,
                name: (if is_free { arg } else { &**new }).to_owned(),
                named.extend(names(&ty));
                None => crate::names::braces(format!("{name} : {ty}")) + " ",
                None if it.is_an_instance => format!("⦃{name} : {ty}⦄ "),
                passed: Some(arg.to_string()),
                ty,
                wanted.push(Binder {
                why = refused;
                }
                }
                }
                } else if is_pub && mark.is_empty() {
                } else {
                });
                };
                };
            && matches!(kind(Some(k + 1)), Some(TokKind::Rw(Rw::Eq | Rw::Colon)));
            (seen.bound.iter().filter(holds)).rfind(|it| it.is_a_variable && it.name == name)
            ));
            ..opts
            .any(|it| it.kind == error.kind)
            .filter(|it| !names(it).iter().any(is_lacking));
            .find(|at| !plain[at + 1..].starts_with(' '))
            .map_err(|why| format!("{why}. Put each argument that isn't a name in parentheses"))?;
            .then(|| (it.span.start as usize, first.to_owned()))
            .unwrap_or(plain.len())
            _ => Vec::new(),
            abstracts && (lets.iter()).any(|it| it.0 == name && it.2 == EntryKind::Def)
            after_a_binder = is_named || it.passed.is_none();
            all += &match it.passed {
            allow_holes: true,
            binders: Vec::new(),
            false
            goal,
            if k == 1 && instances.is_empty() {
            if let Some((_, new)) = self.spelled_out.iter().rfind(|it| it.0 == name) {
            if let Some(value) = it.value.as_ref().filter(|_| !is_kept(&it.name)) {
            if made.binders[k].passed.is_none() {
            if named.contains(&it.name) && it.value.is_none() && !self.has(&it.name) {
            if self.binders[k].passed.is_none() && open.contains(&name) {
            implicits_shown,
            it.find(|c| {
            it.is_an_instance = instances.contains(&&*it.name);
            let (name, ty) = (&it.name, &it.ty);
            let arrow = if after_a_binder { "→ " } else { "" };
            let face = |it: &crate::report::Face| {
            let faces = Vec::from_iter(goal.boundary.iter().map(face)).join(" | ");
            let holds = |it: &&Bound| it.holds.contains(&hole.start) || line.contains(&it.at);
            let holds = |it: &Binder| it.passed.is_none() || named.contains(&it.name);
            let is_free = *kind != EntryKind::Def && !made.has(arg);
            let is_named = (later.chain([&self.result])).any(|it| names(it).contains(name));
            let its = lets.iter().filter(|it| it.2 == kind);
            let later = self.binders[k + 1..].iter().map(|it| &it.ty);
            let levels = own().filter(|it| it.kind == TokenKind::Level);
            let mut depth = 0;
            let mut made = Telescope::of(goal, &stays, (&lets, abstracts), instances)?;
            let mut mark = "";
            let name = self.binders[k].name.clone();
            let named = names(&made.binders[k].ty);
            let new = fresh("w", &|it| !taken.iter().any(|name| name == it));
            let ty = (made.type_of(typed)).ok_or_else(|| too_long(arg))?;
            let typed = if made.entry(new).is_some() { new } else { *arg };
            let variable = before.context.iter().rfind(|it| it.name == *arg);
            lets.push((new, *arg, variable.map_or(EntryKind::Def, |it| it.kind)));
            loop {
            made.bind(names(&ty))?;
            made.binders.push(Binder {
            result = format!("[ {assumed} ] → {result}");
            result = format!("{} [ {faces} ]", whole(&result));
            result: String::new(),
            return Err("remove the arguments in `{ }` and `⦃ ⦄` from the call".to_owned());
            return Err("this hole is checked in several cases. Split them first".to_owned());
            return Err("write the call in the hole, as in `{! helper x y !}`".to_owned());
            return Err(abridged(&refusal.words()));
            return Err(format!("`{name}` is taken. Give the function another name"));
            Some(Matter::ImplicitNotDetermined(finding)) => match &**finding {
            spelled_out: Vec::new(),
            stays,
            String::from_iter(its.map(|(new, arg, _)| format!("let {new} = {arg} in ")))
            taken.push(new.clone());
            Vec::from_iter(levels.map(|it| (&*it.name, &plain[it.at as usize..])))
            wanted.push((
            }
            }
            }
            }
            }
            }
            }
            })
            });
            },
            };
            };
        !its.flat_map(|it| &it.errors)
        !line.trim().is_empty() && line.len() - line.trim_start_matches(' ').len() < own.len()
        &self,
        &self,
        (implicits_shown, refused_all): (bool, &mut bool),
        (lets, abstracts): (&[(String, &str, EntryKind)], bool),
        (matches!(it.kind, Name | QName) && !is_a_label)
        (path, text): (&str, &str),
        (self.stays)(name) || self.binders.iter().any(|it| it.name == name)
        *refused_all = true;
        .filter(|it| antt_text::names::bare(&it.name) == name)
        .filter(|it| signature.contains(&it.site.span.start))
        .filter(|it| signature.contains(&it.span.start) || call.contains(&it.span.start));
        .flat_map(|d| (d.goals.iter().flat_map(|g| &g.decides)).chain(&d.obligations))
        .flat_map(|it| it.telescope.iter().zip(&it.determined));
        .iter()
        .last();
        .map(|it| it.1)
        .map_or(0..0, |(from, it)| from as u32..(from + it.len()) as u32)
        .rows()
        .table
        // (an implicit argument goes first, as far as its type allows)
        // (an instance that is found at the hole may not be found above the declaration)
        // (Each argument is bound by a `let`, so that the goal shows its type and uses its name. Terms go first, since a variable's type may show one.)
        // (one pass is enough: a value names earlier entries only)
        1 => term.to_owned(),
        ["module" | "mod", next, ..] if next.split(['(', '{', '⦃', '[']).next() == Some("_") => {
        ["module", ..] | ["mod", .., "where"] => true,
        [] => return String::new(),
        [one] => (one.strip_prefix('(').map_or(*one, |it| &it[..it.len() - 1])).to_owned(),
        _ => false,
        _ => format!("({term})"),
        all + &term[end..]
        all + if after_a_binder { "→ " } else { "" } + &self.result
        all => all.join(" "),
        breaks
        clippy::disallowed_methods,
        Err(why)
        for (at, name) in heads(term) {
        for (k, (abstracts, instances)) in tries.into_iter().enumerate() {
        for (k, it) in self.binders.iter().enumerate() {
        for (new, arg, kind) in lets {
        for arg in args {
        for it in &mut made.binders {
        for it in goal.context.iter().chain(&goal.opened) {
        for it in self.goal.context.iter().rev() {
        for k in 0..made.binders.len() {
        for k in 0..self.binders.len() {
        found.or_else(|why| again.and_then(Result::ok).ok_or(why))
        from..plain.len() - plain[from..].trim_start_matches(' ').len()
        goal: &'g Goal,
        if !goal.boundary.is_empty() {
        if args.iter().any(|it| it.starts_with(['{', '⦃'])) {
        if let Some(assumed) = &goal.cofibration {
        if let Some(refusal) = asked.refused(&first) {
        if named.iter().any(|it| it == name) && wanted.iter().all(|it| it.0 != name) {
        if taken.iter().any(|it| it == name) {
        instances: &[&str],
        let (above, line) = (place_above(&plain, begins as usize), module_line(&plain));
        let (hole, goals, inside) = seen.hole_to_fill(text, offset)?;
        let (mut all, mut after_a_binder) = (String::new(), false);
        let (mut all, mut end) = (String::new(), 0);
        let (span, asked) = (hole.into(), format!("({}?)", bound.concat()));
        let [before] = goals else {
        let again = refused.then(|| self.helper_shown(text, seen, offset, (true, &mut refused)));
        let asked = Edit { span, text: asked };
        let at = hole.start + asked.len() as u32 - 2;
        let begins = first.decls.iter().rfind(top).map_or(0, |d| d.span.start);
        let binder = |name: &str| {
        let bound = (bound.and_then(|it| Some(it[..end(it)?].trim())))
        let bound = [EntryKind::Def, EntryKind::Term].map(|kind| {
        let bound = from[name.len()..].trim_start().strip_prefix('≥');
        let end = |it: &str| {
        let first = (self.check_under((path, text), &mut vec![asked.clone()], under))
        let first = it.span.text(&plain).split('.').next()?;
        let found = self.helper_shown(text, seen, offset, (false, &mut refused));
        let from = plain[..at].rfind('\n').map_or(0, |it| it + 1);
        let goal = (first.decls.iter().flat_map(|d| &d.goals)).find(|g| g.span.start == at);
        let goal = goal.ok_or(super::NO_HOLE)?;
        let instances = own().filter(|it| plain[..it.at as usize].trim_end().ends_with('⦃'));
        let instances = Vec::from_iter(instances.map(|it| &*it.name));
        let is_a_label = matches!(kind(k.checked_sub(1)), Some(LBrace | LInstance | Semi))
        let is_a_name = |it: &str| fresh(it, &|_| true) == it;
        let is_kept = |name: &str| {
        let is_pub = marks.split_whitespace().any(|it| it == "pub");
        let its = before.decls.iter().filter(|it| it.name == d.name);
        let kind = |at: Option<usize>| Some(tokens.get(at?)?.kind);
        let levels = || {
        let marks = plain.get(above.end..begins as usize).unwrap_or_default();
        let mut any = false;
        let mut breaks = plain[from..].match_indices('\n').map(|it| from + it.0);
        let mut lets = Vec::new();
        let mut made = Telescope {
        let mut refused = false;
        let mut result = made.plain(goal.goal.as_ref().map_or("?", |it| &it.glued));
        let mut taken = Vec::from_iter(seen.names_at(hole.start).into_iter().map(|it| it.0));
        let mut wanted = Vec::new();
        let mut why = String::new();
        let open = match error.message.matter() {
        let open = open.iter().map(|it| it.spelled().to_owned()).collect();
        let own = || (seen.bound.iter()).filter(|it| (begins..hole.start).contains(&it.at));
        let plain = recovery::without_comments(text);
        let Some((name, args)) = words.split_first().filter(|it| is_a_name(it.0)) else {
        let stays = |name: &str| binder(name).is_some_and(|it| it.at < begins);
        let top = |d: &&DeclReport| d.span.start <= hole.start && d.kind != DeclKind::Lifted;
        let tries = [(true, &[][..]), (true, &instances), (false, &instances)];
        let ty = self.entry(name)?.ty.as_ref().filter(|it| !it.cut)?;
        let under = |opts| CheckOptions {
        let why = "antt can't put the signature and the call in their places because the result wouldn't parse";
        let why = format!("the signature does not determine {}", last.shown());
        let words = parts(&inside, " ");
        made.bind(instances.iter().map(|it| it.to_string()).collect())?;
        made.bind(names(&result))?;
        made.result = result;
        None => own,
        offset: u32,
        offset: u32,
        Ok(())
        Ok(any)
        Ok(made)
        open.iter().filter_map(|it| it.binder.clone()).collect(),
        positions.filter_map(|(x, how)| x.as_ref().filter(|x| !x.instance && how.is_none()));
        reason = "the check has ended, and nothing that is cached rests on this"
        return Err((abridged(&error.words()), open));
        return Err((why, vec![last.name.clone()]));
        return Err((why.to_owned(), Vec::new()));
        return Ok(());
        seen: &SurfaceAnalysis,
        seen: &SurfaceAnalysis,
        self.binders.extend(wanted.into_iter().rev());
        self.goal.context.iter().rfind(|it| it.name == name)
        Some(line) => margin(line.as_ptr() as usize - plain.as_ptr() as usize),
        Some(self.plain(ty.stated.as_ref().unwrap_or(&ty.glued)))
        stays: &'g dyn Fn(&str) -> bool,
        taken.extend(before.context.iter().map(|it| it.name.clone()));
        taken.extend(seen.names_at(text.len() as u32).into_iter().map(|it| it.0));
        taken.push(name.to_string());
        text: (&str, &str),
        why,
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
    #[expect(
    ({ all }.find(|it| is_it(it.1)))
    ) -> Result<Helper, String> {
    ) -> Result<Helper, String> {
    ) -> Result<Telescope<'g>, String> {
    ))
    )]
    // (by declaration and kind, since the words can name a line that the new signature has moved)
    /// `h : T` or `pub h : T`, to stand above the hole's declaration, or above its `mutual` block, at the same margin
    /// `lets`: the `let`'s name, the argument, and its kind as a variable or `Def`. `abstracts`: types show a term argument by its `let`'s name. `instances` are bound even if unused.
    /// `refused_all`: each signature that was tried was refused.
    /// argument that is not a variable is replaced by a new variable in the types, if the call still checks. It mostly costs two or three checks. `Err`: why there is none, in words.
    /// Binds the variables among `named`, and those that their types name, as implicit arguments in the goal's order.
    /// For the hole `{! h a b !}` that touches `offset`: a signature of `h` and a call that antt accepts with it. A variable that the signature needs and the call does not pass is implicit if it can be. An
    /// Makes the implicit arguments `open` explicit. Returns whether there was one.
    /// names that the signature does not bind, each with its value
    /// the call, with the variables added that `T` cannot take as implicit arguments
    /// The printed `term`, with each name of [`Self::spelled_out`] replaced by its value.
    /// what the call passes for it; `None`: it is implicit
    /// whether a variable is in scope above the declaration too
    before: &Checked,
    binders: Vec<Binder>,
    checked: &Checked,
    Err((
    fn bind(&mut self, mut named: Vec<String>) -> Result<(), String> {
    fn entry(&self, name: &str) -> Option<&'g Entry> {
    fn has(&self, name: &str) -> bool {
    fn helper_shown(
    fn of(
    fn passes(&mut self, open: &[String]) -> Result<bool, String> {
    fn plain(&self, term: &str) -> String {
    fn type_of(&self, name: &str) -> Option<String> {
    fn written(&self) -> String {
    for &(name, from) in levels {
    format!(" {}", crate::names::braces(inside))
    format!("the type of `{what}` is too long to write out")
    goal: &'g Goal,
    heads(term).into_iter().map(|it| it.1).collect()
    if let Some(error) = checked.stopped.iter().chain(new).next() {
    if let Some(last) = open.next_back() {
    is_an_instance: bool,
    let (named, mut wanted) = (names(ty), Vec::<(&str, String)>::new());
    let [signature, call] = written else {
    let all = all.map(|from| (from, &plain[from..ends(from)]));
    let all = all.map(|it| it.as_ptr() as usize - plain.as_ptr() as usize);
    let all = plain.lines().filter(|it| it.starts_with("mod"));
    let around = plain[..own.start].rsplit('\n').find(further_out);
    let ends = |from: usize| {
    let further_out = |line: &&str| {
    let head = |(k, it): (usize, &crate::token::Token)| {
    let inside = match &Vec::from_iter(wanted.iter().map(|it| &*it.1))[..] {
    let is_it = |line: &str| match Vec::from_iter(line.split_whitespace())[..] {
    let is_lacking = |it: &String| !named.contains(it) && levels.iter().any(|level| level.0 == it);
    let is_new = |d: &DeclReport, error: &crate::elab::error::ElabError| {
    let margin = |at: usize| {
    let mut open =
    let new = (checked.decls.iter()).flat_map(|d| d.errors.iter().filter(move |it| is_new(d, it)));
    let open = (checked.decls.iter())
    let open = Vec::from_iter(open.map(|it| &it.origin));
    let own = margin(at);
    let plain = shown::without_marks(term);
    let positions = row
    let row = checked
    let Some(first) = open.first() else {
    let tokens = shown::tokens_of(&plain, 0..plain.len());
    let why = format!("the call leaves {} undetermined", first.describe);
    match around.filter(|it| it.trim() == "mutual") {
    match parts(term, " ").len() {
    name: &str,
    name: String,
    passed: Option<String>,
    pub call: String,
    pub fn helper(
    pub signature: String,
    result: String,
    spelled_out: Vec<(&'g str, String)>,
    stays: &'g dyn Fn(&str) -> bool,
    tokens.iter().enumerate().filter_map(head).collect()
    ty: String,
    use TokKind::{LBrace, LInstance, Name, QName, Semi};
    written: &[std::ops::Range<u32>],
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
    };
    };
    };
    };
    };
    };
    };
    };
    };
#[derive(Clone, Debug, PartialEq, Eq)]
) -> Result<(), (String, Vec<String>)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The signature of a function that is still to be written, from its call in a hole.
/// `term`, in parentheses if it has several words.
/// The `{ℓ κ}` for the levels that `ty` names. Each of `levels` is a name and the source from its binder on. A bound that names a level which `ty` lacks is left out, since no call would determine that level.
/// The answer of [`Surface::helper`].
/// The bytes of a value that is written out, at most: a chain of `let`s can double at each link.
/// The margin of the line above which the signature goes: that of the declaration at `at`, or of its `mutual` line.
/// The plain names of the printed `term` and the first names of its dotted ones, each with its place. Labels, as `x` in `{x = e}`, are left out.
/// The type of the signature.
/// Where the file's `module` line stands, if it has one.
/// Whether `checked` accepts the signature and the call, which stand at `written`, and refuses nothing that `before` accepts. If not: why, and the implicit arguments that are left open.
const LONGEST: usize = 4096;
fn fits(
fn heads(term: &str) -> Vec<(usize, String)> {
fn level_head(levels: &[(&str, &str)], ty: &str) -> String {
fn module_line(plain: &str) -> std::ops::Range<u32> {
fn names(term: &str) -> Vec<String> {
fn place_above(plain: &str, at: usize) -> std::ops::Range<usize> {
fn too_long(what: &str) -> String {
fn whole(term: &str) -> String {
impl Surface {
impl<'g> Telescope<'g> {
pub struct Helper {
struct Binder {
struct Telescope<'g> {
use antt_ide::TokenKind;
use crate::matter::{Matter, implicit_not_determined::Finding};
use crate::report::{DeclKind, Entry, EntryKind, Goal, abridged};
use crate::session::{CheckOptions, Checked, DeclReport};
use crate::token::{Rw, TokKind};
use super::split::{fresh, with_edits};
use super::{Bound, Edit, Surface, SurfaceAnalysis, recovery, refine::parts, shown};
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
