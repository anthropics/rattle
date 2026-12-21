// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The signature of a function that is still to be written, from its call in a hole.

use super::split::{fresh, with_edits};
use super::{Bound, Edit, Surface, SurfaceAnalysis, recovery, refine::parts, shown};
use crate::matter::{Matter, implicit_not_determined::Finding};
use crate::report::{DeclKind, Entry, EntryKind, Goal, abridged};
use crate::session::{CheckOptions, Checked, DeclReport};
use crate::token::{Rw, TokKind};
use antt_ide::TokenKind;

/// The answer of [`Surface::helper`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Helper {
    /// `h : T` or `pub h : T`, to stand above the hole's declaration, or above its `mutual` block, at the same margin
    pub signature: String,
    /// the call, with the variables added that `T` cannot take as implicit arguments
    pub call: String,
}

impl Surface {
    /// For the hole `{! h a b !}` that touches `offset`: a signature of `h` and a call that antt accepts with it. A variable that the signature needs and the call does not pass is implicit if it can be. An
    /// argument that is not a variable is replaced by a new variable in the types, if the call still checks. It mostly costs two or three checks. `Err`: why there is none, in words.
    pub fn helper(
        &self,
        text: (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
    ) -> Result<Helper, String> {
        let mut refused = false;
        let found = self.helper_shown(text, seen, offset, (false, &mut refused));
        // (an instance that is found at the hole may not be found above the declaration)
        let again = refused.then(|| self.helper_shown(text, seen, offset, (true, &mut refused)));
        found.or_else(|why| again.and_then(Result::ok).ok_or(why))
    }

    /// `refused_all`: each signature that was tried was refused.
    fn helper_shown(
        &self,
        (path, text): (&str, &str),
        seen: &SurfaceAnalysis,
        offset: u32,
        (implicits_shown, refused_all): (bool, &mut bool),
    ) -> Result<Helper, String> {
        let (hole, goals, inside) = seen.hole_to_fill(text, offset)?;
        let words = parts(&inside, " ");
        let is_a_name = |it: &str| fresh(it, &|_| true) == it;
        let Some((name, args)) = words.split_first().filter(|it| is_a_name(it.0)) else {
            return Err("write the call in the hole, as in `{! helper x y !}`".to_owned());
        };
        if args.iter().any(|it| it.starts_with(['{', '⦃'])) {
            return Err("remove the arguments in `{ }` and `⦃ ⦄` from the call".to_owned());
        }
        let [before] = goals else {
            return Err("this hole is checked in several cases. Split them first".to_owned());
        };
        let mut taken = Vec::from_iter(seen.names_at(hole.start).into_iter().map(|it| it.0));
        taken.extend(seen.names_at(text.len() as u32).into_iter().map(|it| it.0));
        if taken.iter().any(|it| it == name) {
            return Err(format!("`{name}` is taken. Give the function another name"));
        }
        taken.extend(before.context.iter().map(|it| it.name.clone()));
        taken.push(name.to_string());
        // (Each argument is bound by a `let`, so that the goal shows its type and uses its name. Terms go first, since a variable's type may show one.)
        let mut lets = Vec::new();
        for arg in args {
            let new = fresh("w", &|it| !taken.iter().any(|name| name == it));
            let variable = before.context.iter().rfind(|it| it.name == *arg);
            taken.push(new.clone());
            lets.push((new, *arg, variable.map_or(EntryKind::Def, |it| it.kind)));
        }
        let bound = [EntryKind::Def, EntryKind::Term].map(|kind| {
            let its = lets.iter().filter(|it| it.2 == kind);
            String::from_iter(its.map(|(new, arg, _)| format!("let {new} = {arg} in ")))
        });
        let (span, asked) = (hole.into(), format!("({}?)", bound.concat()));
        let at = hole.start + asked.len() as u32 - 2;
        let asked = Edit { span, text: asked };
        let under = |opts| CheckOptions {
            allow_holes: true,
            implicits_shown,
            ..opts
        };
        let first = (self.check_under((path, text), &mut vec![asked.clone()], under))
            .map_err(|why| format!("{why}. Put each argument that isn't a name in parentheses"))?;
        if let Some(refusal) = asked.refused(&first) {
            return Err(abridged(&refusal.words()));
        }
        let goal = (first.decls.iter().flat_map(|d| &d.goals)).find(|g| g.span.start == at);
        let goal = goal.ok_or(super::NO_HOLE)?;
        let top = |d: &&DeclReport| d.span.start <= hole.start && d.kind != DeclKind::Lifted;
        let begins = first.decls.iter().rfind(top).map_or(0, |d| d.span.start);
        let plain = recovery::without_comments(text);
        let (above, line) = (place_above(&plain, begins as usize), module_line(&plain));
        let binder = |name: &str| {
            let holds = |it: &&Bound| it.holds.contains(&hole.start) || line.contains(&it.at);
            (seen.bound.iter().filter(holds)).rfind(|it| it.is_a_variable && it.name == name)
        };
        let stays = |name: &str| binder(name).is_some_and(|it| it.at < begins);
        let own = || (seen.bound.iter()).filter(|it| (begins..hole.start).contains(&it.at));
        let levels = || {
            let levels = own().filter(|it| it.kind == TokenKind::Level);
            Vec::from_iter(levels.map(|it| (&*it.name, &plain[it.at as usize..])))
        };
        let instances = own().filter(|it| plain[..it.at as usize].trim_end().ends_with('⦃'));
        let instances = Vec::from_iter(instances.map(|it| &*it.name));
        let marks = plain.get(above.end..begins as usize).unwrap_or_default();
        let is_pub = marks.split_whitespace().any(|it| it == "pub");
        let mut why = String::new();
        let tries = [(true, &[][..]), (true, &instances), (false, &instances)];
        for (k, (abstracts, instances)) in tries.into_iter().enumerate() {
            if k == 1 && instances.is_empty() {
                continue;
            }
            let mut made = Telescope::of(goal, &stays, (&lets, abstracts), instances)?;
            let mut mark = "";
            loop {
                let ty = made.written();
                if !super::solve::is_whole(&ty) {
                    return Err(format!(
                        "part of the type is undetermined or too long to write out: `{ty}`"
                    ));
                }
                let passed = made.binders.iter().filter_map(|it| it.passed.as_deref());
                let call = Vec::from_iter([*name].into_iter().chain(passed)).join(" ");
                let signature = format!("{mark}{name}{} : {ty}", level_head(&levels(), &ty));
                let margin = &plain[above.clone()];
                let declared = Edit {
                    span: antt_ide::Span::new(above.end, above.end),
                    text: format!("{signature}\n{margin}{name} = ?\n\n{margin}"),
                };
                let called = format!("({call})");
                let mut edits = vec![declared, Edit { span, text: called }];
                let checked = self.check_with((path, text), &mut edits, true)?;
                let written = with_edits(text, &edits).1;
                let Err((refused, open)) = fits(&checked, name, &written, &first) else {
                    return Ok(Helper { signature, call });
                };
                why = refused;
                if made.passes(&open)? {
                } else if is_pub && mark.is_empty() {
                    mark = "pub ";
                } else {
                    break;
                }
            }
        }
        *refused_all = true;
        Err(why)
    }
}

/// Whether `checked` accepts the signature and the call, which stand at `written`, and refuses nothing that `before` accepts. If not: why, and the implicit arguments that are left open.
fn fits(
    checked: &Checked,
    name: &str,
    written: &[std::ops::Range<u32>],
    before: &Checked,
) -> Result<(), (String, Vec<String>)> {
    let [signature, call] = written else {
        let why = "antt can't put the signature and the call in their places because the result wouldn't parse";
        return Err((why.to_owned(), Vec::new()));
    };
    // (by declaration and kind, since the words can name a line that the new signature has moved)
    let is_new = |d: &DeclReport, error: &crate::elab::error::ElabError| {
        let its = before.decls.iter().filter(|it| it.name == d.name);
        !its.flat_map(|it| &it.errors)
            .any(|it| it.kind == error.kind)
    };
    let new = (checked.decls.iter()).flat_map(|d| d.errors.iter().filter(move |it| is_new(d, it)));
    if let Some(error) = checked.stopped.iter().chain(new).next() {
        let open = match error.message.matter() {
            Some(Matter::ImplicitNotDetermined(finding)) => match &**finding {
                Finding::ArgumentThatIsNeverInferred { argument, .. } => vec![argument],
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        let open = open.iter().map(|it| it.spelled().to_owned()).collect();
        return Err((abridged(&error.words()), open));
    }
    #[expect(
        clippy::disallowed_methods,
        reason = "the check has ended, and nothing that is cached rests on this"
    )]
    let row = checked
        .table
        .rows()
        .map(|it| it.1)
        .filter(|it| signature.contains(&it.site.span.start))
        .filter(|it| antt_text::names::bare(&it.name) == name)
        .last();
    let positions = row
        .iter()
        .flat_map(|it| it.telescope.iter().zip(&it.determined));
    let mut open =
        positions.filter_map(|(x, how)| x.as_ref().filter(|x| !x.instance && how.is_none()));
    if let Some(last) = open.next_back() {
        let why = format!("the signature does not determine {}", last.shown());
        return Err((why, vec![last.name.clone()]));
    }
    let open = (checked.decls.iter())
        .flat_map(|d| (d.goals.iter().flat_map(|g| &g.decides)).chain(&d.obligations))
        .filter(|it| signature.contains(&it.span.start) || call.contains(&it.span.start));
    let open = Vec::from_iter(open.map(|it| &it.origin));
    let Some(first) = open.first() else {
        return Ok(());
    };
    let why = format!("the call leaves {} undetermined", first.describe);
    Err((
        why,
        open.iter().filter_map(|it| it.binder.clone()).collect(),
    ))
}

/// The margin of the line above which the signature goes: that of the declaration at `at`, or of its `mutual` line.
fn place_above(plain: &str, at: usize) -> std::ops::Range<usize> {
    let margin = |at: usize| {
        let from = plain[..at].rfind('\n').map_or(0, |it| it + 1);
        from..plain.len() - plain[from..].trim_start_matches(' ').len()
    };
    let own = margin(at);
    let further_out = |line: &&str| {
        !line.trim().is_empty() && line.len() - line.trim_start_matches(' ').len() < own.len()
    };
    let around = plain[..own.start].rsplit('\n').find(further_out);
    match around.filter(|it| it.trim() == "mutual") {
        Some(line) => margin(line.as_ptr() as usize - plain.as_ptr() as usize),
        None => own,
    }
}

/// Where the file's `module` line stands, if it has one.
fn module_line(plain: &str) -> std::ops::Range<u32> {
    let ends = |from: usize| {
        let mut breaks = plain[from..].match_indices('\n').map(|it| from + it.0);
        breaks
            .find(|at| !plain[at + 1..].starts_with(' '))
            .unwrap_or(plain.len())
    };
    let all = plain.lines().filter(|it| it.starts_with("mod"));
    let all = all.map(|it| it.as_ptr() as usize - plain.as_ptr() as usize);
