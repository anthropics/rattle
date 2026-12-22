




















                            "suc",
                            arg(app("plus", vec![arg(Ex::name("zero")), arg(Ex::name(n))])),
                            arg(app("plus", vec![arg(Ex::name(n)), arg(Ex::name("zero"))])),
                            vec![arg(app("suc", vec![arg(var("snd"))]))],
                        "plus",
                        "◌∷◌",
                        ))],
                        ],
                        EArg::Ex(x) => EArg::Ex(go(x)),
                        EArg::Ex(x) => EArg::Ex(go(x)),
                        EArg::Imp(n, x) => EArg::Imp(n.clone(), go(x)),
                        EArg::Imp(n, x) => EArg::Imp(n.clone(), go(x)),
                        other => other.clone(),
                        other => other.clone(),
                        vec![
                        vec![arg(app(
                    "suc",
                    )),
                    )),
                    .collect(),
                    .collect(),
                    .collect();
                    .find(|n| !taken(n))
                    .flat_map(|h| [arg(wide(h, 60)), arg(wide(h, 60))])
                    .into_iter()
                    .iter()
                    .iter()
                    .map(|a| match a {
                    .map(|a| match a {
                    .to_string()
                    .unwrap()
                    arg(app(
                    arg(app(
                    arg(app("plus", vec![arg(app("suc", vec![arg(var("fst"))]))])),
                    arg(app("plus", vec![arg(Ex::name("x")), arg(Ex::name("y"))])),
                    arg(app("plus", vec![arg(Ex::name(n)), arg(Ex::name(n))])),
                    assert!(lets.is_empty(), "{}", antt::show(&e));
                    assert_eq!(antt::show(&rest), antt::show(&e));
                    assert_eq!(lets.len(), 1, "{}", antt::show(&e));
                    EArg::Proj(f.into()),
                    Ex::App(Box::new(Ex::name(name)), rest)
                    Ex::name(name)
                    format!("fa {}", "x".repeat(60))
                    format!("fb {}", "x".repeat(60)),
                    format!("r{n}")
                    implicit: false,
                    implicit: false,
                    implicit: false,
                    implicit: p.implicit,
                    n += 1;
                    names: p.names.clone(),
                    names: vec!["w".into()],
                    names: vec!["y".into()],
                    names: vec![binder.into()],
                    ty: Ex::name("T"),
                    ty: Ex::name("T"),
                    ty: go(&p.ty),
                    ty: proj(call("y"), "fst"),
                    unreachable!()
                    vec![arg(app("suc", vec![arg(Ex::name(v))]))],
                    walk(x, path, f);
                    })
                    })
                "k",
                "plus",
                "suc",
                "◌∷◌",
                && antt::show(&c) == text
                &body,
                &mut |_| {
                &|_| true,
                ))],
                .collect(),
                .is_superset(&HashSet::from(["a'", "p", "M", "g", "r", "fst", "A", "X"]))
                .map(|p| antt::PiB {
                [
                ["r", "r'", "r''"]
                ]
                ],
                ],
                antt::PiB {
                antt::PiB {
                args.extend(call("y"));
                args.iter()
                Box::new(app("w", vec![arg(call("fst")), arg(call("snd"))])),
                Box::new(body.clone()),
                Box::new(body.clone()),
                Box::new(Ex::name("tri3")),
                Box::new(go(h)),
                heads
                if binder == "y" {
                if let EArg::Ex(x) | EArg::Imp(_, x) = a {
                let (lets, rest) = run(&e);
                let Ex::App(_, taken) = &c else {
                let mut args = vec![EArg::Imp("A".into(), gap.clone())];
                let rest: Vec<EArg> = args[taken.len()..]
                path.extend(bound_by(x));
                path.extend(p.names.iter().flat_map(|x| bound_by(x)));
                proj(args, f)
                return if rest.is_empty() {
                return;
                return;
                return;
                texts,
                vec![
                vec![
                vec![antt::PiB {
                vec![arg(app(
                vec![arg(Ex::name(a)), arg(app("suc", vec![arg(Ex::name(b))]))],
                vec![LamB::Plain("(r , q)".into())],
                vec![LamB::Plain("r".into())],
                walk(&p.ty, path, f);
                walk(t, path, f);
                }
                }
                } else {
                } else {
                })
                },
                },
                },
                };
                };
                }],
            "ap",
            "ap",
            "f (g x) {A = B} [ i = 0 ] ◌∘◌ ∣◌∣ ◌>>=◌ ◌::◌ ◌|◌"
            "plus",
            "plus",
            "plus",
            "spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x))"
            &mut |taken| {
            &unused,
            &|_| true,
            )
            )
            )
            )
            )
            ))],
            ))],
            );
            );
            );
            );
            .filter(|(_, (n, free, _))| *n >= 2 && *free)
            .into_iter()
            .max_by_key(|(t, (n, _, _))| (t.chars().count() * (n - 1), t.clone()));
            // 'f ' and n characters: 59 and 60
            ],
            antt::show(&lets[0].1),
            app(
            app(
            app(
            arg(plus("x", y)),
            arg(plus(y, "x")),
            arg(s3("x")),
            arg(s3(y)),
            assert!(lets.is_empty(), "{}", antt::show(&body));
            assert_eq!(
            assert_eq!(antt::show(&rest), antt::show(&body));
            assert_eq!(run(&body).0.len(), lets, "{} characters", n + 2);
            Box::new(go(b)),
            Box::new(go(b)),
            Box::new(proj(call("y"), "snd")),
            break;
            bs.iter()
            bs.iter().map(|(x, t)| (x.clone(), go(t))).collect(),
            entry.0 += 1;
            entry.1 &= free;
            Ex::App(
            Ex::App(
            for (x, t) in bs {
            for a in args {
            for e in [pi, sg] {
            for p in bs {
            if !spelled_out(&said) {
            if let Some(c) = call_of(e, bindable)
            if text.chars().count() < MIN_TEXT {
            let (lets, _) = share(
            let (lets, rest) = run(&body);
            let body = app(
            let body = app("k", vec![arg(wide("f", n)), arg(wide("f", n))]);
            let body = app("plus", vec![arg(with_gap("fst")), arg(with_gap("snd"))]);
            let entry = found.entry(text).or_insert((0, true, c));
            let free = !path.iter().any(|b| said.contains(b.as_str()));
            let mut n = 0;
            let n = path.len();
            let n = path.len();
            let n = path.len();
            let pi = Ex::Pi(
            let said = words(&text);
            let sg = Ex::Sg(vec![(binder.into(), Ex::name("T"))], Box::new(body.clone()));
            let Some(c) = call_of(e, bindable) else {
            let text = antt::show(&c);
            let texts: Vec<String> = lets.iter().map(|(_, v)| antt::show(v)).collect();
            let with_gap = |f: &str| {
            path.extend(bs.iter().flat_map(|LamB::Plain(x)| bound_by(x)));
            path.truncate(n);
            path.truncate(n);
            path.truncate(n);
            vec![
            vec![arg(Ex::Lam(
            vec![arg(Ex::Lam(
            vec![arg(proj(call("y"), "fst")), arg(proj(call("y"), "snd"))],
            vec![arg(proj(call("y"), "fst")), arg(proj(call("y"), "snd"))],
            vec![arg(proj(call("y"), "fst")), arg(proj(call("y"), "snd"))],
            walk(b, path, f);
            walk(b, path, f);
            walk(b, path, f);
            walk(h, path, f);
            words("λ (a' , p). M.g r.fst {A = X}")
            {
            }
            }
            }
            }
            }
            }
            }
            },
            };
            };
        )));
        ),
        ),
        );
        );
        );
        );
        );
        );
        );
        );
        );
        .iter()
        .position(|a| matches!(a, EArg::Proj(_)))
        .unwrap_or(args.len());
        // '(y : T) → …' and '(y : T) × …' bind y for what follows: the call, which mentions y,
        // 'fa x…' and 'fb x…', twice each, in either order of appearance: the same saving, so the
        // 'spread {A = _} … .fst' beside 'spread {A = _} … .snd': the two placeholders are two
        // a constructor's argument that is a bare variable is kept as Dim::Var("(r).fst")
        // a declared record's pattern is ONE binder 'r' whose variables are spelled '(r).fst', and
        // a pattern-matching λ's binder is its pattern's text, '(y , p)': one string, two names
        // and the call in a later binder's TYPE stands under the earlier binder
        // bound above the λ, under a name that is not r (r is a word of the text)
        // in every run)
        // one copy is none; and a constructor's application is never bound
        // plus (spread … .fst) (spread … .snd): one 'let', the body projects from its name
        // stays; under a binder it does not mention it goes above
        // terms that print alike, so the calls are left as they are; the same with a hole
        // text -> (copies, none under a binder of a name it mentions, the call)
        // text decides, and the choice is the same in every run
        // the call mentions y, which the pattern binds: nothing is bound above the λ
        // the one that saves most text (the text itself breaks a tie, so the choice is the same
        // the pattern binds r and the body does not use it: the copies do not mention r and ARE
        // the same under 'λ y.': the call mentions y, so nothing is bound above the λ
        ]
        _ => {}
        app("spread", args)
        app(h, vec![arg(Ex::name("x".repeat(n)))])
        args.push(EArg::Proj(f.into()));
        assert!(
        assert!(!spelled_out(&words("f (g ?) x")));
        assert!(!spelled_out(&words("f {A = _} x")));
        assert!(antt::show(&long("a-long-name")).chars().count() >= MIN_TEXT);
        assert!(call("fst").mentions("r"));
        assert!(lets.is_empty());
        assert!(lets.is_empty());
        assert!(lets.is_empty(), "{}", antt::show(&rest));
        assert!(run(&pair).0.is_empty());
        assert!(run(&proj(call("y"), "fst")).0.is_empty());
        assert!(run(&tel).0.is_empty());
        assert!(spelled_out(&words(
        assert!(unused.mentions("r") && unused.mentions("q") && !unused.mentions("p"));
        assert_eq!(
        assert_eq!(antt::show(&rest), "ap (λ (r , q). plus (r').fst (r').snd)");
        assert_eq!(antt::show(&rest), "plus (r).fst (r).snd");
        assert_eq!(antt::show(&rest), antt::show(&under));
        assert_eq!(antt::show(&rest), antt::show(&under));
        assert_eq!(lets.len(), 1);
        assert_eq!(lets.len(), 1);
        assert_eq!(lets[0].0, "r'");
        body = replace(&body, &text, &name, bindable);
        EArg::Ex(e)
        Ex::App(Box::new(Ex::name(h)), args)
        Ex::App(h, args) => {
        Ex::App(h, args) => {
        Ex::Lam(bs, b) => Ex::Lam(bs.clone(), Box::new(go(b))),
        Ex::Lam(bs, b) => {
        Ex::Pi(bs, b) => Ex::Pi(
        Ex::Pi(bs, b) => {
        Ex::Record(fs) => Ex::Record(fs.iter().map(|(n, x)| (n.clone(), go(x))).collect()),
        Ex::Record(fs) => fs.iter().for_each(|(_, x)| walk(x, path, f)),
        Ex::Sg(bs, b) => Ex::Sg(
        Ex::Sg(bs, b) => {
        Ex::Tuple(xs) => Ex::Tuple(xs.iter().map(go).collect()),
        Ex::Tuple(xs) => xs.iter().for_each(|x| walk(x, path, f)),
        for (n, lets) in [(57, 0), (58, 1)] {
        for binder in ["y", "z"] {
        for gap in [Ex::Under, Ex::Hole("why".into())] {
        for heads in [["fa", "fb"], ["fb", "fa"]] {
        let (lets, rest) = run(&body);
        let (lets, rest) = run(&body);
        let (lets, rest) = run(&under);
        let (lets, rest) = run(&under);
        let (lets, rest) = share(
        let best = found
        let body = app(
        let body = app(
        let body = app(
        let body = app(
        let call = |f: &str| {
        let long = |n: &str| {
        let mut found: HashMap<String, (usize, bool, Ex)> = HashMap::new();
        let mut path: Vec<String> = Vec::new();
        let name = fresh(&|n| taken.contains(n));
        let pair = Ex::Tuple(vec![long("a-long-name"), long("a-long-name")]);
        let plus = |a: &str, b: &str| {
        let s3 = |v: &str| {
        let Some((text, (_, _, value))) = best else {
        let taken = words(&whole);
        let tel = Ex::Pi(
        let under = Ex::Lam(vec![LamB::Plain("(y , p)".into())], Box::new(body.clone()));
        let under = Ex::Lam(vec![LamB::Plain("y".into())], Box::new(body.clone()));
        let unused = app(
        let var = |f: &str| Ex::Dim(Dim::Var(format!("(r).{f}")));
        let whole = antt::show(&body);
        lets.push((name, value));
        other => other.clone(),
        return None;
        return None;
        share(body, &mut |_| "r".into(), &|h| h != "◌∷◌")
        use crate::antt::Dim;
        vec![
        walk(&body, &mut path, &mut |e, path| {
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
    !words.contains("_") && !words.contains("?")
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (lets, body)
    /// 'h xxx…x': an application that prints at the head's length, a blank and 'n' characters
    /// 'spread (suc (suc (suc x))) (suc (suc (suc y))) (plus x (suc y)) (plus y (suc x))', over y
    antt::binder_names(binder).map(str::to_string)
    antt::name_runs(text).collect()
    bindable: &dyn Fn(&str) -> bool,
    body: &Ex,
    f(e, path);
    fn a_call_is_bound_from_sixty_characters_of_text_on() {
    fn a_call_that_holds_a_placeholder_or_a_hole_is_not_bound() {
    fn a_call_that_stands_twice_under_projections_is_bound_once_and_not_under_its_binder() {
    fn a_pattern_binder_binds_every_name_in_it() {
    fn a_pi_s_and_a_sigma_s_binder_count_as_a_lambda_s_does() {
    fn a_record_pattern_s_variable_under_a_constructor_mentions_its_binder() {
    fn app(h: &str, args: Vec<EArg>) -> Ex {
    fn arg(e: Ex) -> EArg {
    fn call(y: &str) -> Vec<EArg> {
    fn of_two_calls_that_save_the_same_the_one_with_the_greater_text_is_bound_first() {
    fn proj(mut args: Vec<EArg>, f: &str) -> Ex {
    fn run(body: &Ex) -> (Vec<(String, Ex)>, Ex) {
    fn wide(h: &str, n: usize) -> Ex {
    fresh: &mut dyn FnMut(Taken<'_>) -> String,
    if !args[..k].iter().any(|a| matches!(a, EArg::Ex(_))) {
    if !bindable(head) {
    let Ex::App(h, args) = e else { return None };
    let Ex::Name(head) = &**h else { return None };
    let go = |x: &Ex| replace(x, text, name, bindable);
    let k = args
    let mut body = body.clone();
    let mut lets: Vec<(String, Ex)> = Vec::new();
    match e {
    match e {
    Some(Ex::App(h.clone(), args[..k].to_vec()))
    use super::*;
    while lets.len() < MOST {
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
    }
#[cfg(test)]
) -> (Vec<(String, Ex)>, Ex) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! and no hole '?' (each stands for a term of its own), so two spelled alike may be two terms.
//! both checked in 'share': no binder (λ, Π, Σ) between the 'let' and a copy binds a name the
//! followed the call there (a projection, further arguments).
//! Names are looked for in the PRINTED TEXT, word by word ('words'), not in the expression tree:
//! pattern's text, '(a , p)'; a record pattern's variable is spelled '(r).fst'; an 'elim' is
//! printed once, bound by antt's 'let', and each copy becomes the bound name with whatever
//! read another variable. The text is what antt reads.
//! Sharing: where the same application stands several times in a clause's right-hand side, it is
//! so the clause keeps its meaning as long as the copies are one term. That needs two things,
//! text mentions; and the text holds no placeholder '_' (antt solves each from its own place)
//! text packed into a name), and one missed name lifts a call above its binder or makes a copy
//! The bound text is the repeated text, letter for letter, and antt's 'let' unfolds to its value,
//! the tree keeps names where a walk does not look (a pattern-matching λ's binder is its
/// "Is this name a word of the right-hand side's text?": what 'share' hands to its 'fresh'.
/// 'e' with every application whose bindable part prints as 'text' made an application of
/// 'name' to what followed that part.
/// (The cubical forms, packed names and holes are not looked into: what stands in them is left
/// A field's, a module's and a label's name are words too, which errs on the safe side (a call
/// as it is, by the count and by the replacement alike.)
/// binder may be a pattern, '(a , p)', and then binds every name in it).
/// differ from place to place).
/// Does the text say all there is to the term? Not where a placeholder '_' or a hole '?' stands
/// in it: each of those is a term of its own that the text does not show.
/// name whether its application may be bound.
/// projection (the call whose result is then taken apart), or all of it. None where 'bindable'
/// refuses the head, or where no argument is explicit (the hidden arguments antt fills in can
/// side over their names. 'fresh' is handed the test "is this name a word of the right-hand
/// side's text?" and must give a name of which it says no; 'bindable' says of a head's printed
/// so a variable's use and its binder's name are the same word ('r' in 'λ r.', '(r).fst', 'M.r').
/// stays where it is, a name gets one prime more).
/// The bindings to write before a clause's right-hand side, outermost first, and the right-hand
/// the most bindings made for one right-hand side
/// The names that a binder's text binds, as the walk's path holds them (antt::binder_names: a
/// The part of an application that can be bound: the head with its arguments up to the first
/// the shortest text worth a name
/// The words of a printed text: its name runs, cut as antt's lexer cuts them (antt::name_runs),
/// Visit every sub-expression that this pass looks into, with the names bound on the way to it.
const MIN_TEXT: usize = 60;
const MOST: usize = 8;
fn bound_by(binder: &str) -> impl Iterator<Item = String> + '_ {
fn call_of(e: &Ex, bindable: &dyn Fn(&str) -> bool) -> Option<Ex> {
fn replace(e: &Ex, text: &str, name: &str, bindable: &dyn Fn(&str) -> bool) -> Ex {
fn spelled_out(words: &HashSet<&str>) -> bool {
fn walk(e: &Ex, path: &mut Vec<String>, f: &mut dyn FnMut(&Ex, &[String])) {
fn words(text: &str) -> HashSet<&str> {
mod tests {
pub fn share(
pub type Taken<'a> = &'a dyn Fn(&str) -> bool;
use crate::antt::{self, EArg, Ex, LamB};
use std::collections::{HashMap, HashSet};
}
}
}
}
}
}
}
}
