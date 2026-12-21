

















                        !(clauses[0].at.start < begins as u32 && clauses[1].at.start == its)
                        "one of its constructors can't be written in this file",
                        (&cases[..], round == 0)
                        (between(beside, variable, (&new, bare)), again)
                        at += side.len() + next.len();
                        let bare = is_an_operand(&one.case, at) && !beside.0.contains('◌');
                        let its = at as u32;
                    "a clause above or an index already fixes part of its value. Write the cases by hand",
                    "this clause has a `where` block. Write the cases by hand",
                    (&[][..], false)
                    (_, None) => (new, "?"),
                    (_, Some(at)) => {
                    (Form::Elim, _) => (new, again),
                    ));
                    // (a case that was missing before the split)
                    _ => (&[][..], false),
                    false => place_in(&one.case, &split),
                    Finding::MatchElimWithNoCasesIsMissingACase { cases, .. } => {
                    Finding::MatchMissingCase { cases, .. } => (&cases[..], false),
                    let MatchOverlap { clauses, .. } = &**finding;
                    let mut at = begins;
                    None => "i",
                    return Err(cannot(
                    sides.push(format!("{left} {sign} {right}"));
                    sides.retain(|side| {
                    Some((None, false)) => one_of.unwrap_or("x"),
                    Some((None, true)) => variable,
                    Some((Some(declared), _)) => declared,
                    true => Some(0),
                    }
                    }
                    });
                "a comment in this clause would be lost. Move it first",
                "its induction hypothesis is named. Remove the `→` and that name first, or write the cases by hand",
                && (alone && !are_all(cases, &checked.globals) || taken_above && sides.len() == had)
                && let SkeletonHolds::Variable { name: None }
                (it.holds.parts(), Some(constructor.spelled()))
                ));
                ));
                .check((path, text), &edit)
                .map_err(|why| cannot(&why))?;
                // (a clause above takes one of the cases)
                // (a variable on the left can cover several cases, so one left side can come twice)
                _ => (&[][..], false),
                _ => all,
                else {
                error.message.matter(),
                Form::Elim => elim(&format!(" {all}")),
                given.insert(name.clone());
                if lefts.insert(left.clone()) {
                let (left, right) = match (form, at) {
                let at = match form == Form::Elim || alone {
                let name = fresh(stem, &|it| !taken.contains(it) && !given.contains(it));
                let one_of = variable.strip_suffix('s').filter(|it| !it.is_empty());
                let right = empty.map_or_else(|| right.to_owned(), |y| format!("elim {y} [ ]"));
                let Some((new, empty)) = named(one, at, (variable, &taken), &checked.globals)
                let stem = match fields.get(k) {
                let told = one.split.filter(|_| round == 0);
                names[part] = Some(name);
                return Err(cannot(
                return Err(cannot(
                return Err(cannot(&crate::report::abridged(&error.words())));
                return Err(cannot(&crate::report::abridged(&error.words())));
                return Ok(edit);
                Some(Matter::MissingCases(finding)) => match &**finding {
                Some(Matter::OverlappingClauses(_) | Matter::UnreachableClause(_))
                Some(Matter::OverlappingClauses(finding)) if form != Form::Elim => {
                split.extend(told.map(|at| (one.case.clone(), at as usize)));
                | SkeletonHolds::Dimension { name: None } = it.holds
                || cases.iter().any(|it| it.case.head.is_some() != of_clauses)
                }
                }
                },
                };
                };
                };
                };
            "?"
            &mut place.holds
            (&plain[left.start..at], after)
            ));
            ));
            );
            .bound
            .cons
            .filter(|it| it.is_a_variable && it.name == variable))
            .find(|con| listed.first() == Some(&Some(&*con.name)));
            .iter()
            .iter()
            .name_str(globals.terms().field(con.fields, k).0);
            .terms()
            // (If a clause above matches on `x`, antt checks `elim x [ ]` as a term in each case that this clause covers, and lists the constructors for the first.)
            // (on lines of their own, if this case has one)
            above |= alone && form != Form::Elim;
            case.places[at].holds,
            constructor, parts, ..
            continue;
            edit.span = antt_ide::Span::new(begins, to);
            edit.text = match form {
            for one in cases {
            Form::Cases if before.trim() == "|" => ("↦", format!("\n{before}")),
            Form::Cases | Form::Elim => ("↦", " | ".to_owned()),
            Form::Clauses => ("=", format!("\n{before}")),
            format!("`{}`, where ▢ has type `{}`", it.edit, it.slot_type.glued)
            format!("{before}{new}{after}")
            has_none = has_none.or(is_empty.then_some(at));
            if above
            if form == Form::Elim && !here
            if let Some(it) = places.get(part).filter(|it| it.implicit.is_none())
            if sides.len() == had || sides.is_empty() {
            let (cases, of_the_probe) = match error.message.matter() {
            let after = after.trim_end_matches(['=', '↦']).trim_end();
            let after = plain[at + variable.len()..from].trim_end();
            let all = sides.join(&next);
            let alone = of_the_probe && here && cases.iter().all(|it| it.split.is_none());
            let checked = self
            let had = sides.len();
            let here = edit.written().contains(&error.span.start);
            let is_empty = empty.is_some() && name.as_ref().map(NamedItem::spelled) == empty;
            let of_clauses = form == Form::Clauses && !alone;
            let Some(error) = edit.refused(&checked) else {
            let taken_above = matches!(
            name.take_if(|it| is_taken(it) || place.implicit.is_some() && !is_empty);
            None => Form::Elim,
            None => format!("(elim {variable} [{cases} ])"),
            other => (other.parts(), None),
            part = case.after(part);
            return Err(cannot(
            return Err(cannot(
            return Err(cannot("it's a constructor. Split a variable instead"));
            return Err(cannot(super::IN_A_PROBE));
            SkeletonHolds::Con { constructor, .. } => {
            SkeletonHolds::Con { operator: true, .. }
            Some(_) => format!("elim {variable} [{cases} ]"),
            Some(name.as_ref()?.spelled().to_owned())
            Some(SidesOf::Case) => Form::Cases,
            Some(SidesOf::Clause) => Form::Clauses,
            Some(SidesOf::ClauseWithWhere) => {
            span: antt_ide::Span::new(from, to),
            text: elim(""),
            written
            {
            {
            {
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
        "this edit leaves {what} undetermined. Write {write}"
        "x"
        &self,
        ("=", "}" | ";" | "⦄") | ("(" | "," | "[", ")" | "," | "]") | ("", "") => {
        ("{" | "⦃", _) => format!("{before}{variable} = {new}{after}"),
        (case.head, case.arguments) = (None, 1);
        (goals.iter().flat_map(|g| &g.decides)).any(|it| it.origin.describe == open.origin.describe)
        (name, !matches!(kind, antt_terms::data::FieldKind::Ext))
        (path, text): (&str, &str),
        )
        .chain(all.filter(|e| new.contains(&e.span.start)))
        .chain(its.into_iter().flat_map(|d| &d.errors))
        .find(|at| left.contains(at));
        .map(|it| it.at as usize)
        .map_or("it out, or state the type first".to_owned(), |it| {
        .next()
        .or_else(|| its?.obligations.iter().find(waited))?;
        // (`?a` is copied as `?`, without its name)
        // (the case of a path constructor is listed once those before it are there)
        // (what the left side writes before and after the variable)
        _ => format!("{before}{new}{after}"),
        _ => None,
        _ => None,
        _ if new.contains(' ') && !bare => format!("{before}({new}){after}"),
        all += &edit.text;
        all += &text[end..edit.span.start as usize];
        case.places = case.places[at..case.after(at)].to_vec();
        case.places[0].implicit = None;
        crate::token::lex(it).is_ok_and(|it| matches!(&it.toks[..], [name, _] if one(name)))
        else {
        end = edit.span.end as usize;
        Err(cannot("it has too many cases. Write them by hand"))
        first.is_some() && its.all(|con| listed.contains(&Some(&*con.name)))
        for k in 0..*parts as usize {
        for round in 0..ROUNDS {
        if form == Form::Cases && beside.1.trim_start().starts_with('→') {
        if let SkeletonHolds::Variable { name } | SkeletonHolds::Dimension { name } =
        if names.contains(&(variable.to_owned(), antt_ide::TokenKind::Constructor)) {
        if seen.is_in_a_probe(hole) {
        if text[begins..to] != plain[begins..to] {
        is_con.then(|| shapes.collect())
        let (from, to) = (right.start as usize, right.end as usize);
        let (mut lefts, mut sides) = (BTreeSet::new(), Vec::<String>::new());
        let (mut split, mut above) = (Vec::<(Skeleton, usize)>::new(), false);
        let (sign, next) = match form {
        let again = if written.starts_with('?') {
        let around = seen.sides_of(&plain, hole);
        let before = &plain[plain[..begins].rfind('\n').map_or(0, |it| it + 1)..begins];
        let begins = if form == Form::Elim { from } else { left.start };
        let below = digits.chars().filter(|_| n > 0).filter_map(low);
        let beside = binds.map_or(("", ""), |at| {
        let binds = (seen
        let cannot = |why: &str| format!("can't split `{variable}`: {why}");
        let digits = n.to_string();
        let elim = |cases: &str| match around {
        let fields = fields_of(constructor, globals);
        let first = d
        let form = match around.map(|it| it.of).filter(|_| binds.is_some()) {
        let hole = seen.written_hole_at(offset).map_err(|why| cannot(&why))?.0;
        let is_con = matches!(of.places.get(at)?.holds, SkeletonHolds::Con { .. });
        let left = around.map_or(from, |it| it.left as usize)..from;
        let mut edit = Edit {
        let mut its = (d.cons.iter()).filter(|con| Some(con.sort) == first.map(|it| it.sort));
        let mut part = at + 1;
        let mut taken = BTreeSet::from_iter(names.into_iter().map(|it| it.0));
        let name = (&*name != "_").then(|| crate::names::shown(&name).into_owned());
        let name = globals
        let names = seen.names_at(hole.start);
        let one = |it: &crate::token::Token| it.kind == crate::token::TokKind::Name;
        let others = of.places[..at].iter().chain(&of.places[of.after(at)..]);
        let plain = recovery::without_comments(text);
        let right = around.map_or(hole, |it| it.right);
        let shapes = others.map(|it| match &it.holds {
        let SkeletonHolds::Con {
        let written = &text[hole.start as usize..hole.end as usize];
        matches!(
        offset: u32,
        refused_at(&self.written(), checked)
        return Vec::new();
        seen: &SurfaceAnalysis,
        self.span.start..self.span.start + self.text.len() as u32
        SkeletonHolds::Con { constructor, .. } => constructor.whole(),
        SkeletonHolds::Variable { name } | SkeletonHolds::Dimension { name } => {
        stem
        stem.chars().chain(below).collect::<String>()
        taken.remove(variable);
        variable: &str,
        written.push(all.len() as u32..(all.len() + edit.text.len()) as u32);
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
        } = &place.holds
        } else {
        });
        });
        });
        };
        };
        };
        };
        };
        };
    !is_operator(at) && above.map_or(case.operator, is_operator)
    (!case.holds_what_cannot_be_written()).then_some(())?;
    (0..datas.len()).filter_map(|d| datas.get(d)).any(|d| {
    (all + &text[end..], written)
    (all.filter(|it| is_a_name(it)).find(|it| free(it))).expect("the numbers do not end")
    (checked.stopped.iter())
    (variable, taken): (&str, &BTreeSet<String>),
    ) -> Result<Edit, String> {
    ))
    /// binds `variable`, that is replaced by one for each case; else the hole is replaced by an `elim`. `seen` is this front end's analysis of `text`. It
    /// mostly costs two checks, the last of the edited text, and one more for each case that a clause above takes. `Err`: why there is none, in words.
    /// the case of an `elim` whose value the hole is
    /// the clause whose right side the hole is
    /// The edit that matches on `variable` at the hole that touches `offset`. Where the hole is the whole right side of a clause, or of a case of an `elim`, that
    /// The first error that `checked`, a check with the edit made, has in what it wrote or in the declaration around that.
    /// the hole, as an `elim`
    /// Where `text` stands once the edit is made.
    at: Option<usize>,
    Cases,
    Clauses,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    con.kinds.iter().enumerate().map(field).collect()
    constructor: &NamedItem,
    Elim,
    fn around(of: &Skeleton, at: usize) -> Option<Vec<(u32, Option<&str>)>> {
    for (at, place) in case.places.iter_mut().enumerate() {
    for (at, place) in places.iter().enumerate() {
    for edit in edits {
    globals: &antt_terms::Globals,
    globals: &antt_terms::Globals,
    if let Some(at) = at {
    let (empty, mut has_none) = (one.empty.as_ref().map(NamedItem::spelled), None);
    let (left, right) = (before.trim_end(), after.trim_start());
    let (mut all, mut written, mut end) = (String::new(), Vec::new(), 0);
    let above = (0..at).rfind(|it| at < case.after(*it));
    let all = (0..).map(|n| numbered(stem, n));
    let all = checked.decls.iter().flat_map(|d| &d.errors);
    let datas = globals.datas();
    let datas = globals.datas();
    let empty = empty.map(str::to_owned);
    let empty = renamed.or(empty.filter(|_| has_none.is_some() || at.is_none()));
    let ends = |c: char| is_mark(c) || c.is_whitespace();
    let field = |(k, kind): (usize, &antt_terms::data::FieldKind)| {
    let is_a_name = |it: &str| {
    let is_mark = |c: char| "(){}⦃⦄,;".contains(c);
    let is_operator = |at: usize| {
    let is_taken = |it: &NamedItem| at.is_some() && taken.contains(it.spelled());
    let its = checked.decls.iter().rfind(|d| d.span.start <= new.start);
    let its = checked.decls.iter().rfind(|d| d.span.start <= new.start);
    let left = (left.rmatches(is_mark).next()).filter(|_| left.ends_with(is_mark));
    let left = left.or(before.trim_end().rsplit(ends).next());
    let listed = Vec::from_iter(cases.iter().map(|one| match &one.case.places[0].holds {
    let low = |digit: char| char::from_u32('₀' as u32 + digit as u32 - '0' as u32);
    let mut all = (0..datas.len()).flat_map(|d| datas.get(d).map_or(&[][..], |d| &d.cons));
    let mut all = checked.decls.iter().flat_map(|d| &d.obligations);
    let mut case = one.case.clone();
    let mut given = BTreeSet::from_iter(places.iter().filter_map(|it| match &it.holds {
    let mut names = vec![None; places.len()];
    let mut split = split.iter().rev();
    let numbered = |stem: &str, n: u32| {
    let open = (all.find(|it| new.contains(&it.span.start)))
    let places = &case.places;
    let renamed = has_none.and_then(|at| names[at].as_deref());
    let right = (right.matches(is_mark).next()).filter(|_| right.starts_with(is_mark));
    let right = right.or(after.trim_start().split(ends).next());
    let Some(con) = all.find(|con| Some(&*con.name) == constructor.whole()) else {
    let stem = if is_a_name(&numbered(stem, 1)) {
    let waited = |open: &&Obligation| {
    let what = &open.origin.describe;
    let write = (open.decided_by.first())
    match (left.unwrap_or(""), right.unwrap_or("")) {
    one: &Missing,
    pub fn split(
    pub span: antt_ide::Span,
    pub text: String,
    pub(super) fn refused<'c>(&self, checked: &'c Checked) -> Option<&'c ElabError> {
    pub(super) fn written(&self) -> Range<u32> {
    reason = "read after the check, for an edit that is offered: nothing that is saved goes by it"
    reason = "read after the check, only to suggest names: nothing that is saved goes by it"
    Some((case.written_naming(&|at| names[at].as_deref()), empty))
    Some(format!(
    split.find_map(|(its, at)| (around(case, *at)? == around(its, *at)?).then_some(*at))
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else {
    })
    }));
    }));
    };
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[expect(
#[expect(
) -> Option<(String, Option<String>)> {
) -> Vec<(Option<String>, bool)> {
)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The case split at a hole. antt is asked about the text with `elim x [ ]` for the hole, and its refusal lists the cases that are to be written.
/// [`Edit::refused`], of an edit that wrote `new`.
/// `taken`: the field's own, else one made from `variable`, or `x`, or `i` for a dimension. `None`: this file can't write it.
/// `text` is to stand in the place of `span`.
/// `text` with `edits` made, which are sorted and disjoint, and where each then stands.
/// A left side with the pattern `new` where it writes `variable`. `bare`: an application needs no parentheses there.
/// How often antt is asked for the cases that are still missing.
/// In words, the first blank that `checked` reports as unsolved in the text `new` that fills a hole, or among those that waited for its `goals`.
/// Of each field of `constructor`: the name that it is declared under, if any, and whether it is recursive.
/// The first of `stem`, `stem₁`, … that is a name and is `free`; `x` replaces a stem that can't take a number.
/// The pattern at place `at` of `one`, or all of `one`, and the variable in it whose type is empty, if any. Implicit arguments are left out. An explicit field with no name gets one that is not
/// The place of the split variable in `case`, if `case` differs from one of `split` only there.
/// What the cases replace.
/// Whether `cases` are one for each constructor of a type.
/// Whether the place `at` holds no operator and is an argument of one, as `suc m` in `suc m + n`.
const ROUNDS: usize = 16;
enum Form {
fn are_all(cases: &[Missing], globals: &antt_terms::Globals) -> bool {
fn between((before, after): (&str, &str), variable: &str, (new, bare): (&str, bool)) -> String {
fn fields_of(
fn is_an_operand(case: &Skeleton, at: usize) -> bool {
fn named(
fn place_in(case: &Skeleton, split: &[(Skeleton, usize)]) -> Option<usize> {
impl Edit {
impl Surface {
pub struct Edit {
pub(super) fn fresh(stem: &str, free: &dyn Fn(&str) -> bool) -> String {
pub(super) fn left_open(new: &Range<u32>, goals: &[Goal], checked: &Checked) -> Option<String> {
pub(super) fn refused_at<'c>(new: &Range<u32>, checked: &'c Checked) -> Option<&'c ElabError> {
pub(super) fn with_edits(text: &str, edits: &[Edit]) -> (String, Vec<Range<u32>>) {
use crate::elab::error::ElabError;
use crate::matter::matches::{Missing, Skeleton, SkeletonHolds};
use crate::matter::overlapping_clauses::Finding::MatchOverlap;
use crate::matter::{Matter, NamedItem, missing_cases::Finding};
use crate::report::{Goal, Obligation};
use crate::session::Checked;
use std::collections::BTreeSet;
use std::ops::Range;
use super::{SidesOf, Surface, SurfaceAnalysis, recovery};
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
