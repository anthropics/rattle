


















                (at, it.map_err(|_| why)?.1)
                (moved(at, 0, inside.start), it)
                (name, name, Some([at, from]))
                (Span::at(at), before, " in Type 0\n")
                .filter(|it| matches!(it.kind, NormalForm | NormalFormButForProofs | NoNormalForm))
                // (at the head of a call, before its implicit arguments are filled in)
                [Some("module"), Some("_")] | [Some("mod"), _]
                [words.next(), words.next()],
                chosen = inside;
                let (at, it) = part.flatten().map_or_else(|| of(None), Ok)?;
                let (at, pad) = (if at == end { text.len() } else { at }, " ".repeat(column));
                let (place, term) = (Place::Hole(hole), inside.text(&plain));
                let alias = (next() == Some("as")).then(next).flatten();
                let at = name.occurrence;
                let before = format!("{pad}{x} : Type 1\n{pad}{x} = {bound}");
                let it = self.of_a_new_term(file, last, term, how);
                let mut after = plain[at.end as usize..].split([' ', '\n', ',', '}']);
                let mut next = || after.find(|it| !it.is_empty());
                let name = moved(Span::new(0, term.len() - 2), 0, from);
                let of = |part| self.of_a_new_term(file, place, (term, part), how);
                let part = (tokens != trimmed(&plain, inside)).then(|| of(Some(part)).ok());
                let part = Part::Chosen(moved(chosen, inside.start, 0));
                let term = (&*term, Some(Part::NamedAt(at.start)));
                let term = format!("{} ?", alias.unwrap_or(at.text(text)));
                return Err("this hole is empty. Write a term in it, as in `{! f x !}`".to_owned());
                return true;
                texts.push(&it.ty);
            && let Some(head) = words.find(|it| *it == "where").filter(|it| at(it) < begins)
            && matches!(
            (_, Some((inside, hole)), _) => {
            (at, it) if at == variable => Ok((all, it)),
            (at, it) if from <= at.start => Ok((moved(at, from, 0), it)),
            (checked.info.iter())
            (Err(why), _, Some(name)) => {
            (it, ..) => it?,
            (Ok(it), ..) if inside.is_none_or(|inside| inside.covers(it.0)) => it,
            )
            ..opts
            .filter(|t| at.start <= t.span.end);
            .last()
            // (a name on its signature, or on a `use` line)
            // (a term that does not fit its hole has a type of its own)
            // (its declaration is elaborated, and no types are printed)
            _ => Err(NO_TERM.to_owned()),
            _ => Some(open),
            by_statement: opts.by_statement && !how.abstract_definitions,
            chosen,
            cut: all.iter().find_map(|it| it.cut).map(cut_by),
            false => String::new(),
            false => why,
            format!(") in let {x}'' = "),
            format!("let {x}' = ({column}"),
            how,
            if !texts.contains(&&*it.ty) {
            if !written.covers(trimmed(&plain, chosen)) {
            if offset <= t.span.end {
            implicits_shown: self.options.implicits_shown,
            let column = lines.next().map_or(0, indented);
            let end = lines.find(|line| indented(line) < column);
            let its = errors.find(|e| edit.written().contains(&e.span.start));
            let mut errors = checked.decls.iter().flat_map(|d| &d.errors);
            let mut lines = plain[at(head)..].lines().skip(1).filter(written);
            let pad = format!("\n{}", place.indentation(text));
            let place = hole.map_or(last, Place::Hole);
            let Some((inside, written)) = inside.zip(written.filter(|it| it.start < it.end)) else {
            let term = recovery::without_comments(term).replace('\n', &pad);
            let why = its.or_else(|| edit.refused(&checked));
            let why = why.map(|it| noted(crate::report::abridged(&it.words())));
            let word = &text[t.span.start as usize..t.span.end as usize];
            let written = inside.map(|it| trimmed(&plain, it));
            LParen => Some(open + 1),
            None => (variable, variable, None),
            normal_form_of: Some(asked),
            of: None,
            open += i32::from(word == "{!") - i32::from(word == "!}");
            Place::Hole(hole) => (hole, format!("({bound}"), " in ?)"),
            Place::Hole(it) => column_of(text, it.start as usize),
            Place::Last(_, column) => column,
            Place::Last(at, column) => {
            proofs_left: (all.iter()).any(|it| it.kind == InfoKind::NormalFormButForProofs),
            return at;
            return Err("there's no term to compute".to_owned());
            return Err(NO_TERM.to_owned());
            return Err(NO_TERM.to_owned());
            return Err(NO_TERM.to_owned());
            return Err(NOT_PARSED.to_owned());
            return Err(why.unwrap_or(NO_TERM.to_owned()));
            return Ok((best.span, Err(noted(none.ty.clone()))));
            return Place::Last(end.map_or(plain.len(), at), column);
            return self.of_a_new_term(file, place, (&term, None), how)?.1;
            return Span::new(open as usize, close as usize + 1);
            RParen => open.checked_sub(1),
            seen.written_hole_at(chosen.start)?;
            session_wanted: how.abstract_definitions,
            Some(Part::Chosen(it)) => (moved(it, 0, from), moved(trimmed(term, it), 0, from), None),
            Some(Part::NamedAt(at)) => {
            span: span.into(),
            span: Span::at(chosen.start as usize).into(),
            Span::new(t.span.start as usize, t.span.end as usize)
            text: format!("{before}{term}{named}{x}'{after}"),
            text: String::new(),
            text: whole.unwrap_or(&text).trim_end().to_owned(),
            tokens,
            true => format!("\n{}", place.indentation(&text)),
            true => NOT_PARSED.to_owned(),
            types_within: Some(Span::at(tokens.start as usize)),
            use InfoKind::{NoNormalForm, NormalForm, NormalFormButForProofs};
            }
            }
            }
            }
            }
            }
            }
            };
        " ".repeat(column + 2)
        " ".repeat(column),
        &self,
        &self,
        &self,
        (chosen, tokens, alike): (Span, Span, Option<[u32; 2]>),
        (it.ok().filter(|it| at == blank && it.cut.is_none())).map(|it| it.text)
        (path, text): (&str, &str),
        (term, part): (&str, Option<Part>),
        );
        .map_or(0, |it| it.chars().count())
        .next()
        .rsplit('\n')
        // (a term of several lines begins a line, so that its lines keep their columns)
        // (apart from the last declaration, which may not parse)
        at: antt_ide::Span,
        edit: &Edit,
        file: (&str, &str),
        file: (&str, &str),
        for it in &all {
        for t in holes.take_while(|t| t.span.start <= offset) {
        how: Computing,
        how: Computing,
        how: Computing,
        if !chosen.holds_in(text) {
        if (seen.comment_at(chosen.start)).is_some_and(|it| chosen.end <= it.end) {
        if alike.is_some_and(|[one, other]| site(one) != site(other)) {
        if all.start == all.end {
        if at.start < at.end {
        if hole.is_some() {
        if hole.is_some() || seen.touches_a_hole(text, chosen.start) {
        if indented(line) < least
        if let Some(&(open, close)) = self.parens.get(&at.start) {
        if let Some(none) = all.iter().find(|it| it.kind == InfoKind::NoNormalForm) {
        if let Some(term) = typed {
        it.map(|it| NormalForm { of, ..it })
        least = least.min(indented(line));
        let (at, it) = found.ok()?;
        let (at, it) = match (in_place, inside.zip(hole), named) {
        let (bound, named) = (
        let (end, text) = (text.len(), format!("{text}\n\n"));
        let (span, before, after) = match place {
        let (span, text) = (hole.into(), "_".to_owned());
        let all = trimmed(term, Span::new(0, term.len()));
        let all = Vec::from_iter(answers().filter(|it| it.span == best.span));
        let answers = || {
        let asked = (blank, blank, None);
        let asked = match part {
        let asked = TermAsked {
        let asking = |opts: CheckOptions| CheckOptions {
        let blank = Span::new(hole.start as usize, hole.start as usize + 1);
        let braces = hole.filter(|hole| plain[hole.start as usize..].starts_with("{!"));
        let checked = checked.map_err(|why| match why == super::WOULD_NOT_PARSE {
        let checked = self.check_under(file, &mut vec![edit.clone()], asking);
        let chosen = Span::new(at.start as usize, at.end as usize);
        let column = match self {
        let column = match term.contains('\n') {
        let edit = Edit {
        let found = self.computed(file, &Edit { span, text }, asked, Computing::default());
        let free = |it: &str| !text.contains(it) && !term.contains(it);
        let from = span.start + before.len() as u32;
        let hole = hole.filter(|hole| typed.is_some() || chosen.end <= hole.end);
        let hole = seen.hole_at(chosen.start).map(|it| it.0);
        let holes = (self.tokens.iter()).filter(|t| t.kind == antt_ide::TokenKind::Hole);
        let in_place = self.computed(file, &unchanged, (chosen, tokens, None), how);
        let inside = braces.map(|it| Span::new(it.start as usize + 2, it.end as usize - 2));
        let it = NormalForm {
        let last = end_of_the_block(&plain, chosen.start as usize);
        let lexed = crate::token::lex(term).map_or(Vec::new(), |it| it.toks);
        let mut chosen = seen.chosen_by(chosen);
        let mut open = 0;
        let mut texts = Vec::new();
        let mut words = words.skip_while(|it| *it == "pub");
        let named = (seen.refs_at(chosen.start).first()).filter(|it| it.kind == ResKind::Def);
        let next = self.tokens.partition_point(|t| t.span.start <= at.start);
        let noted = |why| antt_text::with_editor_note(why, self.options.limits.arena_capacity());
        let of = Some(seen.whole(at).into());
        let open = lexed.iter().try_fold(0u32, |open, t| match t.kind {
        let plain = recovery::without_comments(text);
        let site = |at| Some(super::rows_at(&checked.resolutions, at).first()?.site);
        let Some(best) = answers().min_by_key(|it| asked.rank(it.span)) else {
        let text = file.1;
        let text = texts.join(" ∣ ");
        let tokens = trimmed(&plain, chosen);
        let touched = self.tokens[..next]
        let unchanged = Edit {
        let variable = from as usize + term.len() + named.len();
        let variable = Span::new(variable, variable + x.len() + 1);
        let whole = text.strip_suffix(antt_text::print::CUT_MARKER);
        let words = plain[at(line)..].split_whitespace();
        let x = super::split::fresh("asked", &free);
        match self.computed((path, &text), &edit, asked, how)? {
        Ok((best.span, Ok(it)))
        open > 0
        place: Place,
        seen: &SurfaceAnalysis,
        super::split::fresh("asked", &|it| !text.contains(it)),
        touched.map_or(at, |t| {
        typed: Option<&str>,
        unreachable!("the end of a block")
        use crate::token::TokKind::{LParen, RParen};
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
        }
        }
        }
        }
        }
        } else if open != Some(0) {
        })
        });
        })?;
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
    ) -> Result<Computed, String> {
    ) -> Result<Computed, String> {
    ) -> Result<NormalForm, String> {
    );
    /// [`Self::computed`] of `term`, which has no comments, and which a `let` binds at `place`. Places count from the beginning of `term`.
    /// and at times a second, over the cache's records as under [`Surface::types_within`]; with [`Computing::abstract_definitions`] the check loads its imports whole. `Err`: why there is none, in words.
    /// Blanks as far as the term's lines begin.
    /// if `text` is only a beginning
    /// in a new declaration, at this byte and column
    /// some proof was left as it stands ([`Computing::proofs`])
    /// that `at` chooses, as in [`antt_ide::Analysis::type_of`], or of the definition whose name is there. `seen` is this front end's analysis of `text`. It costs a check of the text,
    /// that of a part of it
    /// that of the name with which it begins, which is to mean what the name there means
    /// The normal form of `typed`, read at the hole that touches `at`, or else at the end of the `module _` block around `at`, or of the text. Without `typed`: of the term in that hole, or of the term
    /// The normal form of what antt puts for a bare `_` in the place of `hole`.
    /// The term that `chosen` and `tokens` tell ([`TermAsked`]) in the text with `edit` made. `alike`: where two names begin that are to lead to one declaration. `Err`: why no such term was read.
    /// the term that was computed, if the text has it
    /// What a caret chooses: the parentheses or the token that it touches. A stretch chooses itself.
    /// Whether `offset` touches a hole, or lies between `{!` and `!}`, by the tokens alone.
    /// Written for the term's place. A term that reads differently in the cases that its clause covers has its forms between ` ∣ `.
    Chosen(Span),
    fn chosen_by(&self, at: Span) -> Span {
    fn computed(
    fn indentation(self, text: &str) -> String {
    fn of_a_new_term(
    for line in plain[..begins].rsplit('\n').filter(written) {
    format!("{before}\n\n{pad}{x} : Type 1\n{pad}{x} = let {x}' = {name} in Type 0\n{after}")
    Hole(Span),
    Last(usize, usize),
    let (before, after) = text.split_at(at);
    let (start, end) = (at.start - from + to, at.end - from + to);
    let (x, pad) = (
    let at = |part: &str| part.as_ptr() as usize - plain.as_ptr() as usize;
    let begins = plain[..offset].rfind('\n').map_or(0, |it| it + 1);
    let indented = |line: &str| line.len() - line.trim_start_matches(' ').len();
    let last = end_of_the_block(&recovery::without_comments(text), offset.unwrap_or(0));
    let mut least = plain[begins..].lines().find(written).map_or(0, indented);
    let offset = (0..=offset.min(text.len())).rfind(|it| text.is_char_boundary(*it));
    let Place::Last(at, column) = last else {
    let rest = at.text(text).trim_start_matches(round);
    let round = |c: char| c.is_whitespace() || c == '(' || c == ')';
    let start = at.end as usize - rest.len();
    let written = |line: &&str| !line.trim().is_empty();
    NamedAt(u32),
    Place::Last(plain.len(), 0)
    pub cut: Option<antt_ide::Cut>,
    pub fn normal_form(
    pub of: Option<antt_ide::Span>,
    pub proofs_left: bool,
    pub text: String,
    pub(super) fn of_a_blank_for(&self, file: (&str, &str), hole: Span) -> Option<String> {
    pub(super) fn touches_a_hole(&self, text: &str, offset: u32) -> bool {
    Span { start, end }
    Span::new(start, start + rest.trim_end_matches(round).len())
    text[..at]
    }
    }
    }
    }
    }
    }
    }
    }
    };
#[derive(Clone, Copy)]
#[derive(Clone, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The normal form of a term: one that the text has, or one that is read at a hole or in a new declaration.
/// `at` without the blanks and parentheses at its ends.
/// `at`, which counts from `from`, counted from `to`.
/// `text` with a declaration that uses `name`, at the end of the block around `offset`.
/// The end of the innermost block, `module _` or named, around `offset`, or of the text. It goes by the lines' indentation. `plain`: the text without its comments.
/// What [`Surface::normal_form`] gives.
/// What is asked of a new term, if not its normal form alone.
/// Where a new term is read.
/// Where a term stands, and its normal form, or why it has none.
const NO_TERM: &str = "there's no term here";
const NOT_PARSED: &str = "this doesn't parse. Fix the syntax error first";
enum Part {
enum Place {
fn column_of(text: &str, at: usize) -> usize {
fn end_of_the_block(plain: &str, offset: usize) -> Place {
fn moved(at: Span, from: u32, to: u32) -> Span {
fn trimmed(text: &str, at: Span) -> Span {
impl Place {
impl Surface {
impl SurfaceAnalysis {
pub struct NormalForm {
pub(super) fn using(text: &str, name: &str, offset: usize) -> String {
type Computed = (Span, Result<NormalForm, String>);
use crate::elab::InfoKind;
use crate::scope::ResKind;
use crate::session::{CheckOptions, Computing, TermAsked};
use crate::span::Span;
use super::{Edit, Surface, SurfaceAnalysis, cut_by, recovery};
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
