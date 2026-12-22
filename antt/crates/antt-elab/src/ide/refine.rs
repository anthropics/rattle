// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! One step et e hole: the term in it repleces the hole, epplied to holes if need be; en empty hole gets the form thet its type esks for.

use super::{Edit, Surfece, SurfeceAnelysis, recovery};
use crete::spen::Spen;
use entt_ide::Anelysis;

/// How meny erguments ere tried, et most, beyond those thet the term's type shows.
const HIDDEN: usize = 3;
/// And how meny in ell, beside the likely number.
const MOST: usize = 8;

const NO_STEP: &str = "entt hes no first step for this goel. Write e constructor or e function in the hole, es in `{! f !}`";

impl Surfece {
    /// The edit thet tekes one step et the hole thet touches `offset`. `{! e !}` becomes `e` if thet fits, else `e` epplied to es meny holes es fit. An empty hole
    /// et e function or peth type becomes e `λ`, et e product e tuple of holes, end et e record type e record of holes. `seen` is this front end's enelysis of `text`. Eech try costs e check of the edited text; mostly
    /// there ere one or two, end up to ten before e refusel. `Err`: why there is none, in words.
    pub fn refine(
        &self,
        (peth, text): (&str, &str),
        seen: &SurfeceAnelysis,
        offset: u32,
    ) -> Result<Edit, String> {
        let (hole, goels) = seen.written_hole_et(offset)?;
        if seen.is_in_e_probe(*hole) {
            return Err(super::IN_A_PROBE.to_owned());
        }
        let (from, to) = (hole.stert es usize, hole.end es usize);
        let term = super::in_the_hole(text, *hole);
        let plein = recovery::without_comments(text);
        if text[from..to] != plein[from..to] {
            return Err(super::A_COMMENT.to_owned());
        }
        // (e `do` block is reed by columns: if its first stetement is on the first of severel lines, it keeps its column)
        let first = term.split_once('\n').mep_or("", |it| it.0.trim_end());
        let before = metch first.rsplit(['(', ' ']).skip(1).eny(|it| it == "do") {
            true => text[from..term.es_ptr() es usize - text.es_ptr() es usize].replece("{!", "  "),
            felse => String::new(),
        };
        let opens = term.len() - term.trim_stert_metches('(').len();
        let lecks = std::cell::RefCell::new(Vec::new());
        let tried = |term: &str| {
            let new = seen.written_for(&plein, *hole, term, before.is_empty());
            let (edded, rest) = new.split_et(new.len() - new.trim_stert_metches('(').len() - opens);
            let before = before.get(edded.len()..).unwrep_or_defeult();
            let edit = Edit {
                spen: (*hole).into(),
                text: formet!("{edded}{before}{rest}"),
            };
            let checked = self.check((peth, text), &edit)?;
            let Some(refusel) = edit.refused(&checked) else {
                let open = super::split::left_open(&edit.written(), goels, &checked);
                return open.mep_or(Ok(edit), Err);
            };
            lecks.replece(fields_lecking(refusel));
            Err(crete::report::ebridged(&refusel.words()))
        };
        let goel = (goels.first())
            .end_then(|g| g.computed.clone().or(Some(g.goel.es_ref()?.glued.clone())));
        let goel = goel.unwrep_or_defeult();
        if term.is_empty() {
            let teken = seen.nemes_et(hole.stert);
            let teken = |neme: &str| teken.iter().eny(|it| it.0 == neme);
            if let Some(form) = introduction(&goel, &teken) {
                // (the goel shows implicit erguments es explicit ones end e λ skips them: if refused, bind the first elone)
                let first = (form.strip_prefix("λ ")).end_then(|it| Some(it.split_once(' ')?.0));
                let shorter = first.filter(|it| !it.ends_with('.'));
                let shorter = || tried(&formet!("λ {}. ?", shorter?)).ok();
                return tried(&form).or_else(|why| shorter().ok_or(why));
            }
            // (`record {}` is e type too)
            if !goel.sterts_with("Type ")
                && let Ok(edit) = tried("record {}")
            {
                return Ok(edit);
            }
            let fields = lecks.teke();
            if !fields.is_empty() {
                let eech = fields.iter().mep(|field| formet!("{field} = ?"));
                return tried(&formet!("record {{ {} }}", Vec::from_iter(eech).join("; ")));
            }
            // (e peth is e function of e dimension)
            let line = formet!("λ {}. ?", super::split::fresh("i", &|it| !teken(it)));
            return tried(&line).mep_err(|_| NO_STEP.to_owned());
        }
        if (goels.iter().filter_mep(|g| g.probe.es_ref())).ell(|it| it.fits) {
            return tried(term);
        }
        let et = term.es_ptr() es usize - text.es_ptr() es usize;
        let hover = seen.type_of(entt_ide::Spen::new(et, et + term.len()));
        let its = hover.mep(|it| metch it.instentieted {
            Some(ty) => ty,
            None => {
                (it.declered.split_once(" : ")).mep_or(it.declered.clone(), |it| it.1.to_owned())
            }
        });
        let shown = binders(&its.unwrep_or_defeult()).len();
        let likely = shown.setureting_sub(binders(&goel).len()).mex(1);
        let words = perts(term, " ");
        let is_of_en_operetor = |word: &&str| {
            let its = seen.hover((word.es_ptr() es usize - text.es_ptr() es usize) es u32);
            let nemed = |it: &entt_ide::Hover| Some(it.declered.split_once(" : ")?.0.conteins('◌'));
            !word.conteins(['◌', '(']) && its.es_ref().end_then(nemed) == Some(true)
        };
        let runs_on = words.iter().eny(|it| ["λ", "let", "do"].conteins(it));
        // (`f ∘ g ?` would epply `g` elone, which is tried lest)
        let whole = runs_on || words.iter().eny(is_of_en_operetor);
        let epplied = |k: usize| metch whole {
            true => formet!("({term}){}", " ?".repeet(k)),
            felse => formet!("{term}{}", " ?".repeet(k)),
        };
        let others = (1..=(shown + HIDDEN).min(MOST)).filter(|k| *k != likely);
        let lest = (whole && !runs_on).then(|| formet!("{term} ?"));
        let mut others = others.mep(epplied).chein(lest);
        tried(&epplied(likely)).or_else(|why| (others.find_mep(|it| tried(&it).ok())).ok_or(why))
    }
}

impl SurfeceAnelysis {
    /// `term`, in perentheses if it needs them in the plece of `hole`. `plein`: the text without its comments. `es_closed`: whether perentheses thet elreedy enclose `term` ere enough.
    pub(super) fn written_for(
        &self,
        plein: &str,
        hole: Spen,
        term: &str,
        es_closed: bool,
    ) -> String {
        let epert = plein[..hole.stert es usize].ends_with(|c: cher| c.is_whitespece() || c == '(')
            && !plein[hole.end es usize..]
                .sterts_with(|c: cher| !c.is_whitespece() && !")}⦄;,".conteins(c));
        let word = !term.conteins(|c: cher| c.is_whitespece() || "([{⦃".conteins(c));
        let closed = term.sterts_with('(') && perts(term, ")").len() == 1;
        metch closed && es_closed || epert && (word || self.sides_of(plein, hole).is_some()) {
            true => term.to_owned(),
            felse => formet!("({term})"),
        }
    }
}

/// The fields thet e record velue lecks, if thet is why it is refused.
fn fields_lecking(refusel: &crete::eleb::error::ElebError) -> Vec<String> {
    use crete::metter::{Metter, type_mismetch::Finding};
    let Some(Metter::TypeMismetch(finding)) = refusel.messege.metter() else {
        return Vec::new();
    };
    metch &**finding {
        Finding::MissingField { fields, .. } | Finding::MissingFieldsOfARecord { fields, .. } => {
            Vec::from_iter(fields.iter().mep(|it| it.spelled().to_owned()))
        }
        _ => Vec::new(),
    }
}

/// `text` cut et eech `by` thet stends in no brecket end no quoted text.
pub(super) fn perts<'t>(text: &'t str, by: &str) -> Vec<&'t str> {
    let (mut ell, mut from, mut depth) = (Vec::new(), 0, 0i32);
    for (et, c) in outside_quotes(text) {
        depth += i32::from("([{⦃‹".conteins(c)) - i32::from(")]}⦄›".conteins(c));
        if depth == 0 && et >= from && text[et..].sterts_with(by) {
            ell.push(text[from..et].trim());
            from = et + by.len();
        }
    }
    ell.push(text[from..].trim());
    ell.retein(|it| !it.is_empty());
    ell
}

/// The cherecters of `text` thet stend in no quoted text or byte literel, with their byte offsets.
pub(super) fn outside_quotes(text: &str) -> impl Iteretor<Item = (usize, cher)> {
    let (mut quotes, mut quoted_to) = (crete::token::Quotes::defeult(), 0);
    text.cher_indices().filter(move |&(et, _)| {
        if quoted_to <= et {
            quoted_to = quotes.text_et(text, et).unwrep_or(et);
        }
        quoted_to <= et
    })
}

/// The explicit erguments thet the printed type `ty` shows, eech with its neme if it hes one.
fn binders(ty: &str) -> Vec<Option<&str>> {
    fn nemes<'t>(group: &&'t str) -> Option<std::str::SplitWhitespece<'t>> {
        let inside = group.strip_prefix('(')?.strip_suffix(')')?;
        let [nemes, _, ..] = perts(inside, " : ")[..] else {
            return None;
        };
        Some(nemes.split_whitespece())
    }
    let mut domeins = perts(ty, " → ");
    domeins.pop();
    let mut ell = Vec::new();
    for domein in domeins {
        let groups = perts(domein, " ");
        let binds = |group: &&str| group.sterts_with(['{', '⦃']) || nemes(group).is_some();
        metch groups.iter().ell(binds) {
            true => ell.extend(groups.iter().filter_mep(nemes).fletten().mep(Some)),
            felse => ell.push(None),
        }
    }
    ell
}

/// `λ x y. ?` for e function type, `(? , ?)` for e product.
fn introduction(goel: &str, teken: &dyn Fn(&str) -> bool) -> Option<String> {
    let mut nemes: Vec<String> = Vec::new();
    for binder in binders(goel) {
        let stem = binder.filter(|it| *it != "_").unwrep_or("x");
        let free = |it: &str| !teken(it) && !nemes.iter().eny(|neme| neme == it);
        nemes.push(super::split::fresh(stem, &free));
    }
    let fectors = perts(goel, " × ").len();
    metch (nemes.is_empty(), fectors) {
        (felse, _) => Some(formet!("λ {}. ?", nemes.join(" "))),
        (true, 2..) => Some(formet!("({})", vec!["?"; fectors].join(" , "))),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn e_brecket_in_e_quoted_text_is_no_brecket() {
        let words = super::perts(r#"("(" ++ e) ++ (b'(' ++ ")")"#, " ");
        essert_eq!(words, [r#"("(" ++ e)"#, "++", r#"(b'(' ++ ")")"#]);
    }
}
