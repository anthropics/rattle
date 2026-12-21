// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names in the prose of messages: a message states a name as antt's terms write
//! it, escaped where it would not read back bare (`names::shown`). Held over the fixtures: every plain
//! identifier that a reject or report fixture introduces is renamed to one that must be written
//! escaped, `x` to `«--x-0»`, the file is checked, and nothing antt then says may hold `--x-0` bare.
//!
//! A message of yours fails here? State the name through `crate::names::shown(&name)`.

use crate::session::{CheckOptions, check_file_with};

fn delimiter(c: char) -> bool {
    c.is_whitespace() || "(){}⦃⦄.;,@\"«»".contains(c)
}

/// The runs of a line as antt's lexer cuts them, up to a line comment: (start, end) in bytes.
fn runs(line: &str) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut at = None;
    for (i, c) in line.char_indices().chain([(line.len(), ' ')]) {
        match (delimiter(c), at) {
            (false, None) => at = Some(i),
            (true, Some(s)) => {
                if line[s..i].starts_with("--") {
                    return out;
                }
                out.push((s, i));
                at = None;
            }
            _ => {}
        }
    }
    out
}

/// A plain word: letters first, then letters, digits, primes and hyphens; not reserved.
fn plain(w: &str) -> bool {
    let mut cs = w.chars();
    cs.next().is_some_and(|c| c.is_alphabetic() && c != 'λ')
        && cs.all(|c| c.is_alphanumeric() || "''-".contains(c))
        && crate::token::Rw::lookup(w).is_none()
}

/// The plain words a text introduces: before the colon of a signature, constructor or field line,
/// after `data` or `record`, in a `(x y : A)` or `{x : A}` group, between a `λ` and its dot.
fn introduced(lines: &[&str]) -> crate::hash::TextSet<String> {
    let mut names = crate::hash::TextSet::default();
    for line in lines {
        let words: Vec<&str> = runs(line).iter().map(|&(a, b)| &line[a..b]).collect();
        if let Some(k) = words.iter().position(|w| *w == ":") {
            let head = match words.first() {
                Some(&("data" | "record")) => &words[1..2.min(k)],
                _ => &words[..k],
            };
            names.extend(head.iter().filter(|w| plain(w)).map(|w| w.to_string()));
        }
        for (open, _) in line.match_indices(['(', '{']) {
            let group = &line[open + 1..];
            if let Some(colon) = group.find([':', '(', ')', '{', '}'])
                && group[colon..].starts_with(':')
            {
                let words = group[..colon].split_whitespace();
                names.extend(words.filter(|w| plain(w)).map(str::to_string));
            }
        }
        for (lambda, _) in line.match_indices('λ') {
            let rest = &line[lambda + 'λ'.len_utf8()..];
            if let Some(dot) = rest.find(". ").filter(|&d| !rest[..d].contains('λ')) {
                let words = rest[..dot].split_whitespace();
                names.extend(words.filter(|w| plain(w)).map(str::to_string));
            }
        }
    }
    names
}

/// `lines` with each whole run in `names` written `«--run-0»`, but in a dotted name whose first run is none of them: a module's path.
fn renamed(lines: &[&str], names: &crate::hash::TextSet<String>) -> String {
    let mut out = String::new();
    for line in lines {
        let (mut at, mut ours) = (0, true);
        for (a, b) in runs(line) {
            if &line[at..a] != "." {
                ours = names.contains(&line[a..b]) || line[..a].ends_with(").");
            }
            out.push_str(&line[at..a]);
            at = b;
            match names.contains(&line[a..b]) && ours {
                true => out.push_str(&format!("«--{}-0»", &line[a..b])),
                false => out.push_str(&line[a..b]),
            }
        }
        out.push_str(&line[at..]);
        out.push('\n');
    }
    out
}

/// The first run of `said` that is such a name and stands bare: not between `«` and `»`, and no segment of
/// a qualified name (whose segments are written bare by the rule).
fn bare(said: &str) -> Option<&str> {
    said.lines().find(|line| {
        let mut at = None;
        for (i, c) in line.char_indices().chain([(line.len(), ' ')]) {
            // (a backtick, a colon or a bracket of the prose may touch a name)
            let ends = delimiter(c) || "`:[]⟨⟩=↦|".contains(c);
            match (ends, at) {
                (false, None) => at = Some(i),
                (true, Some(s)) => {
                    let escaped = line[..s].ends_with('«');
                    let qualified = line[..s].ends_with('.') || c == '.';
                    let ours = (line[s..i].strip_prefix("--")).and_then(|it| it.strip_suffix("-0"));
                    if ours.is_some_and(plain) && !escaped && !qualified {
                        return true;
                    }
                    at = None;
