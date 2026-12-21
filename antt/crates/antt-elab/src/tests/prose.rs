









                        !matches!(e.kind, crate::elab::error::ElabErrorKind::KernelRejected(_))
                        return true;
                    .chain(goals)
                    .chain(notes)
                    .chain(open)
                    .collect::<Vec<_>>()
                    .filter(|e| {
                    .map(|e| e.words().into_owned());
                    at = None;
                    if ours.is_some_and(plain) && !escaped && !qualified {
                    let escaped = line[..s].ends_with('«');
                    let ours = (line[s..i].strip_prefix("--")).and_then(|it| it.strip_suffix("-0"));
                    let qualified = line[..s].ends_with('.') || c == '.';
                    return out;
                    }
                    })
                && group[colon..].starts_with(':')
                (false, None) => at = Some(i),
                (true, Some(s)) => {
                ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
                .filter_map(|s| bare(s))
                .map(|l| format!("{name}: {l}")),
                // (what the KERNEL says of a name it states directly is not ours to write)
                _ => &words[..k],
                _ => {}
                allow_holes: holes,
                at = None;
                dirs.push(p);
                errors
                false => out.push_str(&line[a..b]),
                files.push(p);
                if line[s..i].starts_with("--") {
                let errors = (d.errors.iter())
                let goals = d.goals.iter().map(crate::report::goal_text);
                let notes = d.notes.iter().map(|(_, n)| n.clone());
                let open = d.obligations.iter().map(crate::report::obligation_text);
                let words = group[..colon].split_whitespace();
                let words = rest[..dot].split_whitespace();
                names.extend(words.filter(|w| plain(w)).map(str::to_string));
                names.extend(words.filter(|w| plain(w)).map(str::to_string));
                ours = names.contains(&line[a..b]) || line[..a].ends_with(").");
                out.push((s, i));
                Some(&("data" | "record")) => &words[1..2.min(k)],
                true => out.push_str(&format!("«--{}-0»", &line[a..b])),
                }
                }
            (false, None) => at = Some(i),
            (true, Some(s)) => {
            .any(|l| l.contains("-- flags: --allow-holes"));
            .iter()
            .take(6)
            // (a backtick, a colon or a bracket of the prose may touch a name)
            _ => {}
            at = b;
            continue;
            if &line[at..a] != "." {
            if let Some(colon) = group.find([':', '(', ')', '{', '}'])
            if let Some(dot) = rest.find(". ").filter(|&d| !rest[..d].contains('λ')) {
            if p.is_dir() {
            let c = super::internal::none_in(&file, check_file_with(&text, opts));
            let ends = delimiter(c) || "`:[]⟨⟩=↦|".contains(c);
            let group = &line[open + 1..];
            let head = match words.first() {
            let of_decls = c.decls.iter().flat_map(|d| {
            let opts = CheckOptions {
            let p = e.expect("entry").path();
            let rest = &line[lambda + 'λ'.len_utf8()..];
            let stopped = c.stopped.iter().map(|e| e.words().into_owned());
            match (ends, at) {
            match names.contains(&line[a..b]) && ours {
            names.extend(head.iter().filter(|w| plain(w)).map(|w| w.to_string()));
            out.push_str(&line[at..a]);
            said.iter()
            stopped.chain(of_decls).collect()
            {
            }
            }
            }
            }
            }
            }
            }
            } else if p.extension().is_some_and(|x| x == "antt") {
            });
            };
            };
        "  z s : N -- z",
        "`M.«--x-0»`",
        "`«--x-0'»`",
        "`«--x-0»` is not in scope",
        "data N : Type 0 where",
        "data «--N-0» : Type 0 where\n  «--z-0» «--s-0» : «--N-0» -- z\n«--f-0» : («--a-0» «--b-0» : «--N-0») → M.z → «--N-0»\n«--f-0» «--a-0» = λ «--x-0» «--y-0». «--a-0».«--z-0»\n"
        "f : (a b : N) → M.z → N",
        "f a = λ x y. a.z",
        "in copies of these fixtures with every identifier `x` they introduce renamed `«--x-0»`, {} message(s) state such a name bare, `--x-0`, where it must be written escaped; state a name through `crate::names::shown(&name)`:\n{}",
        "pass `--allow-holes`",
        "{run} files, {lines_said} messages, {escaped} of them with a renamed name in them: too few to mean much"
        && crate::token::Rw::lookup(w).is_none()
        && cs.all(|c| c.is_alphanumeric() || "''-".contains(c))
        );
        assert_eq!(bare(fine), None, "{fine}");
        escaped += said.iter().filter(|s| s.contains("-0»")).count();
        false
        for (a, b) in runs(line) {
        for (i, c) in line.char_indices().chain([(line.len(), ' ')]) {
        for (lambda, _) in line.match_indices('λ') {
        for (open, _) in line.match_indices(['(', '{']) {
        for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
        found.extend(
        found.is_empty(),
        found.join("\n")
        found.len(),
        if let Some(k) = words.iter().position(|w| *w == ":") {
        if names.is_empty() {
        let (mut at, mut ours) = (0, true);
        let file = f.clone();
        let holes = lines
        let lines: Vec<&str> = src.lines().collect();
        let mut at = None;
        let name = f.file_name().unwrap().to_string_lossy().to_string();
        let names = introduced(&lines);
        let said: Vec<String> = antt_terms::with_large_stack(move |_| {
        let src = std::fs::read_to_string(f).expect("readable");
        let text = renamed(&lines, &names);
        let words: Vec<&str> = runs(line).iter().map(|&(a, b)| &line[a..b]).collect();
        lines_said += said.len();
        match (delimiter(c), at) {
        out.push('\n');
        out.push_str(&line[at..]);
        renamed(&lines, &names),
        root.join("fixtures/surface/reject"),
        root.join("fixtures/surface/report"),
        run += 1;
        run > 200 && lines_said > 300 && escaped > 300,
        }
        }
        }
        }
        }
        }
        }
        }
        });
    );
    );
    );
    ] {
    ];
    ];
    assert!(
    assert!(
    assert!(bare("`--x-0` is not in scope").is_some());
    assert!(bare("the case --x-0 ↦ ?").is_some());
    assert_eq!(
    assert_eq!(sorted, ["N", "a", "b", "f", "s", "x", "y", "z"]);
    c.is_whitespace() || "(){}⦃⦄.;,@\"«»".contains(c)
    cs.next().is_some_and(|c| c.is_alphabetic() && c != 'λ')
    files.sort();
    for (i, c) in line.char_indices().chain([(line.len(), ' ')]) {
    for f in &files {
    for fine in [
    for line in lines {
    for line in lines {
    let (mut run, mut lines_said, mut escaped) = (0, 0, 0);
    let lines = [
    let mut at = None;
    let mut cs = w.chars();
    let mut dirs = vec![
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    let mut found: Vec<String> = Vec::new();
    let mut names = crate::hash::TextSet::default();
    let mut out = String::new();
    let mut out = Vec::new();
    let names = introduced(&lines);
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let sorted: Vec<&str> = names.sorted().map(String::as_str).collect();
    names
    out
    out
    said.lines().find(|line| {
    while let Some(d) = dirs.pop() {
    }
    }
    }
    }
    }
    }
    })
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A message of yours fails here? State the name through `crate::names::shown(&name)`.
//! escaped, `x` to `«--x-0»`, the file is checked, and nothing antt then says may hold `--x-0` bare.
//! identifier that a reject or report fixture introduces is renamed to one that must be written
//! it, escaped where it would not read back bare (`names::shown`). Held over the fixtures: every plain
//! Names in the prose of messages: a message states a name as antt's terms write
/// `lines` with each whole run in `names` written `«--run-0»`, but in a dotted name whose first run is none of them: a module's path.
/// A plain word: letters first, then letters, digits, primes and hyphens; not reserved.
/// a qualified name (whose segments are written bare by the rule).
/// after `data` or `record`, in a `(x y : A)` or `{x : A}` group, between a `λ` and its dot.
/// The first run of `said` that is such a name and stands bare: not between `«` and `»`, and no segment of
/// The instruments of the test above.
/// The plain words a text introduces: before the colon of a signature, constructor or field line,
/// The runs of a line as antt's lexer cuts them, up to a line comment: (start, end) in bytes.
fn a_message_states_a_name_as_terms_write_it() {
fn bare(said: &str) -> Option<&str> {
fn delimiter(c: char) -> bool {
fn introduced(lines: &[&str]) -> crate::hash::TextSet<String> {
fn plain(w: &str) -> bool {
fn renamed(lines: &[&str], names: &crate::hash::TextSet<String>) -> String {
fn runs(line: &str) -> Vec<(usize, usize)> {
fn the_renaming_and_the_search_do_what_they_say() {
use crate::session::{CheckOptions, check_file_with};
}
}
}
}
}
}
}
}
