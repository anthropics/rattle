











                && let Ok(edit) = tried("record {}")
                (it.declared.split_once(" : ")).map_or(it.declared.clone(), |it| it.1.to_owned())
                .starts_with(|c: char| !c.is_whitespace() && !")}⦄;,".contains(c));
                // (the goal shows implicit arguments as explicit ones and a λ skips them: if refused, bind the first alone)
                let each = fields.iter().map(|field| format!("{field} = ?"));
                let first = (form.strip_prefix("λ ")).and_then(|it| Some(it.split_once(' ')?.0));
                let open = super::split::left_open(&edit.written(), goals, &checked);
                let shorter = first.filter(|it| !it.ends_with('.'));
                let shorter = || tried(&format!("λ {}. ?", shorter?)).ok();
                return Ok(edit);
                return open.map_or(Ok(edit), Err);
                return tried(&form).or_else(|why| shorter().ok_or(why));
                return tried(&format!("record {{ {} }}", Vec::from_iter(each).join("; ")));
                span: (*hole).into(),
                text: format!("{added}{before}{rest}"),
            !word.contains(['◌', '(']) && its.as_ref().and_then(named) == Some(true)
            && !plain[hole.end as usize..]
            .and_then(|g| g.computed.clone().or(Some(g.goal.as_ref()?.glued.clone())));
            // (`record {}` is a type too)
            // (a path is a function of a dimension)
            all.push(text[from..at].trim());
            Err(crate::report::abridged(&refusal.words()))
            false => all.push(None),
            false => format!("({term})"),
            false => format!("{term}{}", " ?".repeat(k)),
            false => String::new(),
            from = at + by.len();
            if !fields.is_empty() {
            if !goal.starts_with("Type ")
            if let Some(form) = introduction(&goal, &taken) {
            lacks.replace(fields_lacking(refusal));
            let (added, rest) = new.split_at(new.len() - new.trim_start_matches('(').len() - opens);
            let before = before.get(added.len()..).unwrap_or_default();
            let checked = self.check((path, text), &edit)?;
            let edit = Edit {
            let fields = lacks.take();
            let its = seen.hover((word.as_ptr() as usize - text.as_ptr() as usize) as u32);
            let line = format!("λ {}. ?", super::split::fresh("i", &|it| !taken(it)));
            let named = |it: &antt_ide::Hover| Some(it.declared.split_once(" : ")?.0.contains('◌'));
            let new = seen.written_for(&plain, *hole, term, before.is_empty());
            let Some(refusal) = edit.refused(&checked) else {
            let taken = seen.names_at(hole.start);
            let taken = |name: &str| taken.iter().any(|it| it.0 == name);
            None => {
            quoted_to = quotes.text_at(text, at).unwrap_or(at);
            return Err(super::A_COMMENT.to_owned());
            return Err(super::IN_A_PROBE.to_owned());
            return None;
            return tried(&line).map_err(|_| NO_STEP.to_owned());
            return tried(term);
            Some(ty) => ty,
            true => all.extend(groups.iter().filter_map(names).flatten().map(Some)),
            true => format!("({term}){}", " ?".repeat(k)),
            true => term.to_owned(),
            true => text[from..term.as_ptr() as usize - text.as_ptr() as usize].replace("{!", "  "),
            Vec::from_iter(fields.iter().map(|it| it.spelled().to_owned()))
            {
            }
            }
            }
            }
            };
            };
        &self,
        &self,
        (false, _) => Some(format!("λ {}. ?", names.join(" "))),
        (path, text): (&str, &str),
        (true, 2..) => Some(format!("({})", vec!["?"; factors].join(" , "))),
        // (`f ∘ g ?` would apply `g` alone, which is tried last)
        // (a `do` block is read by columns: if its first statement is on the first of several lines, it keeps its column)
        _ => None,
        _ => Vec::new(),
        as_closed: bool,
        assert_eq!(words, [r#"("(" ++ a)"#, "++", r#"(b'(' ++ ")")"#]);
        depth += i32::from("([{⦃‹".contains(c)) - i32::from(")]}⦄›".contains(c));
        Finding::MissingField { fields, .. } | Finding::MissingFieldsOfARecord { fields, .. } => {
        hole: Span,
        if (goals.iter().filter_map(|g| g.probe.as_ref())).all(|it| it.fits) {
        if depth == 0 && at >= from && text[at..].starts_with(by) {
        if quoted_to <= at {
        if seen.is_in_a_probe(*hole) {
        if term.is_empty() {
        if text[from..to] != plain[from..to] {
        let (from, to) = (hole.start as usize, hole.end as usize);
        let (hole, goals) = seen.written_hole_at(offset)?;
        let [names, _, ..] = parts(inside, " : ")[..] else {
        let apart = plain[..hole.start as usize].ends_with(|c: char| c.is_whitespace() || c == '(')
        let applied = |k: usize| match whole {
        let at = term.as_ptr() as usize - text.as_ptr() as usize;
        let before = match first.rsplit(['(', ' ']).skip(1).any(|it| it == "do") {
        let binds = |group: &&str| group.starts_with(['{', '⦃']) || names(group).is_some();
        let closed = term.starts_with('(') && parts(term, ")").len() == 1;
        let first = term.split_once('\n').map_or("", |it| it.0.trim_end());
        let free = |it: &str| !taken(it) && !names.iter().any(|name| name == it);
        let goal = (goals.first())
        let goal = goal.unwrap_or_default();
        let groups = parts(domain, " ");
        let hover = seen.type_of(antt_ide::Span::new(at, at + term.len()));
        let inside = group.strip_prefix('(')?.strip_suffix(')')?;
        let is_of_an_operator = |word: &&str| {
        let its = hover.map(|it| match it.instantiated {
        let lacks = std::cell::RefCell::new(Vec::new());
        let last = (whole && !runs_on).then(|| format!("{term} ?"));
        let likely = shown.saturating_sub(binders(&goal).len()).max(1);
        let mut others = others.map(applied).chain(last);
        let opens = term.len() - term.trim_start_matches('(').len();
        let others = (1..=(shown + HIDDEN).min(MOST)).filter(|k| *k != likely);
        let plain = recovery::without_comments(text);
        let runs_on = words.iter().any(|it| ["λ", "let", "do"].contains(it));
        let shown = binders(&its.unwrap_or_default()).len();
        let stem = binder.filter(|it| *it != "_").unwrap_or("x");
        let term = super::in_the_hole(text, *hole);
        let tried = |term: &str| {
        let whole = runs_on || words.iter().any(is_of_an_operator);
        let word = !term.contains(|c: char| c.is_whitespace() || "([{⦃".contains(c));
        let words = parts(term, " ");
        let words = super::parts(r#"("(" ++ a) ++ (b'(' ++ ")")"#, " ");
        match closed && as_closed || apart && (word || self.sides_of(plain, hole).is_some()) {
        match groups.iter().all(binds) {
        names.push(super::split::fresh(stem, &free));
        offset: u32,
        plain: &str,
        quoted_to <= at
        return Vec::new();
        seen: &SurfaceAnalysis,
        Some(names.split_whitespace())
        term: &str,
        tried(&applied(likely)).or_else(|why| (others.find_map(|it| tried(&it).ok())).ok_or(why))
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
    #[test]
    ) -> Result<Edit, String> {
    ) -> String {
    /// `term`, in parentheses if it needs them in the place of `hole`. `plain`: the text without its comments. `as_closed`: whether parentheses that already enclose `term` are enough.
    /// at a function or path type becomes a `λ`, at a product a tuple of holes, and at a record type a record of holes. `seen` is this front end's analysis of `text`. Each try costs a check of the edited text; mostly
    /// The edit that takes one step at the hole that touches `offset`. `{! e !}` becomes `e` if that fits, else `e` applied to as many holes as fit. An empty hole
    /// there are one or two, and up to ten before a refusal. `Err`: why there is none, in words.
    all
    all
    all.push(text[from..].trim());
    all.retain(|it| !it.is_empty());
    domains.pop();
    fn a_bracket_in_a_quoted_text_is_no_bracket() {
    fn names<'t>(group: &&'t str) -> Option<std::str::SplitWhitespace<'t>> {
    for (at, c) in outside_quotes(text) {
    for binder in binders(goal) {
    for domain in domains {
    let (mut all, mut from, mut depth) = (Vec::new(), 0, 0i32);
    let (mut quotes, mut quoted_to) = (crate::token::Quotes::default(), 0);
    let factors = parts(goal, " × ").len();
    let mut all = Vec::new();
    let mut domains = parts(ty, " → ");
    let mut names: Vec<String> = Vec::new();
    let Some(Matter::TypeMismatch(finding)) = refusal.message.matter() else {
    match &**finding {
    match (names.is_empty(), factors) {
    pub fn refine(
    pub(super) fn written_for(
    text.char_indices().filter(move |&(at, _)| {
    use crate::matter::{Matter, type_mismatch::Finding};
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
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! One step at a hole: the term in it replaces the hole, applied to holes if need be; an empty hole gets the form that its type asks for.
/// `text` cut at each `by` that stands in no bracket and no quoted text.
/// `λ x y. ?` for a function type, `(? , ?)` for a product.
/// And how many in all, beside the likely number.
/// How many arguments are tried, at most, beyond those that the term's type shows.
/// The characters of `text` that stand in no quoted text or byte literal, with their byte offsets.
/// The explicit arguments that the printed type `ty` shows, each with its name if it has one.
/// The fields that a record value lacks, if that is why it is refused.
const HIDDEN: usize = 3;
const MOST: usize = 8;
const NO_STEP: &str = "antt has no first step for this goal. Write a constructor or a function in the hole, as in `{! f !}`";
fn binders(ty: &str) -> Vec<Option<&str>> {
fn fields_lacking(refusal: &crate::elab::error::ElabError) -> Vec<String> {
fn introduction(goal: &str, taken: &dyn Fn(&str) -> bool) -> Option<String> {
impl Surface {
impl SurfaceAnalysis {
mod tests {
pub(super) fn outside_quotes(text: &str) -> impl Iterator<Item = (usize, char)> {
pub(super) fn parts<'t>(text: &'t str, by: &str) -> Vec<&'t str> {
use antt_ide::Analysis;
use crate::span::Span;
use super::{Edit, Surface, SurfaceAnalysis, recovery};
}
}
}
}
}
}
}
}
