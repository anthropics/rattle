















                    .expect("a name");
                    .map(|k| (entry.term(&mut names, &mut g, at(k), &scope)).expect("a term"));
                    .name(&super::nm(HOST[name]), at(name))
                    g.app(entry_of_the_list, Argument::Explicit(call), at(name));
                ..GuestScope::default()
                .filter_map(|it| it.strip_prefix("also tried: "));
                .lines()
                ["first_of", "search"].map(|it| entry.prelude().named(it)[0].global);
                assert!(said.contains("`unfold … in`"), "{said}");
                assert_eq!(out.reports[0].status, Status::Rejected, "{}", HOST[name]);
                g.clause(Lhs::Alias, row, Vec::new(), at(name));
                g.set_abstract();
                let [two, form, call, next, ty] = [5, 2, refused, 4, 6]
                let calls = g.tuple(vec![first, next], at(name));
                let entry_of_the_list =
                let entry_of_the_list = g.app(two, Argument::Explicit(form), at(name));
                let first = g.tactic(search, 0, at(name), vec![entry_of_the_list], at(name));
                let it = names
                let mut g = entry.builder().group(&[], &[]);
                let out = entry.submit(&names, &g.function(it, ty).expect("built"));
                let row = g.tactic(first_of, 0, at(name), vec![calls], at(name));
                let said = out.reports[0].errors[0].words();
                uses,
            entry.finish(&names);
            for (refused, name) in [(1, 7), (3, 8)] {
            let [first_of, search] =
            let all = said
            let mut entry = Entry::open("Host", &lines, &mut resolve, options).expect("opens");
            let mut names = NameTable::new(&host, brand);
            let options = CheckOptions::on(stack);
            let said = crate::message::antt_syntax::message(&d.errors[0].message);
            let scope = GuestScope {
            let start = HOST[..k].iter().map(|it| it.len() + 1).sum::<usize>();
            let uses = crate::plugin::use_tree_at(&host, at(0), stack).expect("a use line");
            Span::new(start, start + HOST[k].len())
            Vec::from_iter(all.map(str::to_string))
            }
            };
        "early",
        "first_of (assumption, search only (q-suc _) steps 200000, hlevel)".into(),
        "it : (a b : B) → Q (mixed b) → Q (mixed b)\nit t t k = k\nit f f k = k\nit a b k = {row}\n"
        "late",
        "M.{N, z, t, L, nil, one, two}",
        "N",
        "search only t",
        "search only t",
        "search only z",
        "two",
        "unfold one in (let q : L _ = nil in z)",
        assert_eq!(lines(&row), [line("search")], "{row}");
        branded(|brand| {
        crate::report::matter_json(&mut data, &d.errors[0].message, &|_| ().into());
        data.to_string()
        format!("first_of (assumption only (q-suc _), {FAILS}, hlevel)"),
        format!("first_of (assumption, first_of ({FAILS}, hlevel))"),
        format!("first_of (assumption, {FAILS})"),
        format!("first_of ({FAILS}, rw q-suc)"),
        format!("first_of ({FAILS}, {in_a_list})"),
        let at = |k: usize| {
        let c = check_file(&src, stack);
        let calls = d.spent.iter().flat_map(|it| &it.tactic_calls);
        let host = HOST.join("\n");
        let lines = [ImportLine::new("M", Span::default())];
        let mut data = serde_json::json!({});
        let mut resolve = MemoryModules([("M".to_string(), M.to_string())].into_iter().collect());
        look((c.decls.iter().find(|d| d.name == "it")).expect("declared"))
        of_it(&format!("it : Q (spin many)\nit = {row}\n"), |d| {
        Vec::from_iter(calls.map(|it| (it.tactic.clone(), it.gave_the_term)))
        })
        });
        };
    );
    // (after the call that is told, before it, in a row inside, before a call in a list, and with a blank in a list)
    // (not of the call that is told, nor of one that looked to the end; and what reads alike is told once)
    // (the row serves two cases, and its first call one of them)
    ] {
    ];
    assert!(data.contains(r#""form":"another-call-gave-up""#), "{data}");
    assert!(lines(&format!("first_of ({FAILS}, assumption)")).is_empty());
    assert_eq!(lines(&row), [line("search"), line("cc")]);
    assert_eq!(of_it(&once, gave), both(false));
    assert_eq!(of_it(&twice, gave), both(true));
    const HOST: [&str; 9] = [
    const M: &str = "pub data N : Type 0 where\n  z : N\n\npub data B : Type 0 where\n  t : B\n\npub data L (A : Type 0) : Type 0 where\n  nil : L A\n\nunfoldable pub one : N\none = z\n\npub two : N → N → N\ntwo a b = a\n";
    for row in [
    let both = |first| [("search".into(), first), ("assumption".into(), true)];
    let data = of_it(&row, |d| {
    let gave = |d: &DeclReport| {
    let in_a_list = "assumption only (let p : Q zero = assumption in p)";
    let line = |call| format!("`{call}` stopped at a limit of its own; call it alone to see which");
    let lines = |row: &str| {
    let once = format!("it : Q (spin many) → Q (spin many)\nit h = {row}\n");
    let row = format!("first_of (assumption, {FAILS}, cc steps 10, {FAILS})");
    let row = format!("first_of ({FAILS}, assumption)");
    let row = format!("it : Q (spin many)\nit = first_of (assumption, {FAILS})\n");
    let src = format!("{HEAD}{decls}");
    let twice = format!(
    super::with_large_stack(move |stack| {
    super::with_large_stack(|stack| {
    use crate::build::{Argument, Lhs};
    use crate::names::{NameTable, branded};
    use crate::session::entry::{Entry, GuestScope, ImportLine};
    use crate::session::{CheckOptions, MemoryModules, Status};
    use crate::span::Span;
    }
    })
    });
    });
    };
    };
  f : B
  q : (n : ℕ) → Q (suc n)
  suc : ℕ → ℕ
  t : B
  zero : ℕ
";
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is told of the calls of a `first_of`: which gave the term (s7 §7.1), and which gave up.
/// A host gives its texts any places, so what is written after a refused call goes by the tree.
abbrev dbl : ℕ → ℕ
abbrev many : ℕ
abbrev mixed : B → ℕ
abbrev spin : ℕ → ℕ
const FAILS: &str = "search only q-suc steps 200000";
const HEAD: &str = "\
data B : Type 0 where
data Q : ℕ → Type 0 where
data ℕ : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
fn a_form_before_a_refused_call_is_read_wherever_the_host_has_put_them() {
fn a_refusal_tells_of_the_other_calls_that_gave_up() {
fn of_it<T: Send + 'static>(decls: &str, look: fn(&DeclReport) -> T) -> T {
fn the_report_says_which_calls_gave_the_term() {
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))))))
mixed f = suc zero
mixed t = spin many
q-suc : (n : ℕ) → Q (suc n)
q-suc n = q n
spin (suc n) = spin n
spin zero = suc zero
use crate::session::{DeclReport, check_file};
}
}
}
}
