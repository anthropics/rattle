






































                        "its advice points back to the sentence, which comes after it: \"{back}\""
                    "its finding tells the author to `{verb}`: that is advice"
                    "its first line does not say what to write: {}",
                    ));
                    lines[0]
                    wrong(&format!(
                 t{k} {plain} {unary} {binary} w = w\n\n"
                " for it",
                " there",
                "name it",
                "take it out",
                "that argument",
                "that call",
                "that clause",
                "that face",
                "that type",
                "this one",
                "t{k} : ({plain} : Type 0) ({unary} : Type 0 → Type 0) ({binary} : Type 0 → Type 0 → Type 0) → ({print}) → Stop\n\
                "{:?} is wanted of its advice, and it is {has:?}",
                ));
                ));
                .errors
                .expect("declared");
                .find(|d| d.name == name)
                .first()
                .unwrap_or_else(|| panic!("{name} is admitted"));
                argument,
                entry: first,
                entry: self.entry(n),
                if advice.contains(back) {
                named_in_the_text,
                panic!("{name}: {finding:?}")
                panic!("{name}: {}", e.words())
                part_of: None,
                s.advice
                typed_over_before: false,
                typed_over_before: false,
                whole,
                wrong(&format!(
                wrong(&format!(
                }
            "\n{code}{}{shows}\n  {}\n",
            "fs",
            "suc g k fz Fin T",
            "{code}"
            "ℕ Bool a b i m n x true false zero φ ψ",
            (*print, actual.clone())
            (None, _) => Advice::None,
            (None, _) => {}
            (Some(_), false) => Advice::Bears,
            (Some(_), true) => Advice::MayNotBear,
            (Some(advice), false) => text += &format!("  WRITE: {advice}\n"),
            (Some(advice), true) => text += &format!("  PERHAPS: {advice}\n"),
            ));
            );
            ..*self.not_before("a", None)
            ..self.entry(n)
            .clone()
            .get(print)
            .unwrap_or_else(|| panic!("no sample prints `{print}`: add it to PRINTS"))
            // (it stands BEFORE the sentence in the lines, so it cannot lean on it)
            // (of advice in several lines, a list of clauses to paste, the first leads; the lines leave out the colon at its end)
            ] {
            actual: self.t("false"),
            asked: *asked(Rule::Binder, Premise::OtherSide),
            asked_of: TypeOrValue::Value,
            assert_eq!(antt_syntax::part(&actual.part()), *print, "{name}");
            before,
            before: self.entry(before),
            check_file_with(text, CheckOptions::on(stack))
            compared: *self.either_way(),
            expected: self.t("true"),
            for back in [
            hangs_on: first.map(|n| HangsOn {
            hangs_on: Some(HangsOn {
            if !lines[0].contains(&begins) {
            if finding.contains(&format!(". {capital} ")) || finding.contains(&format!(": {verb} "))
            if shows.is_empty() { "" } else { ": " },
            index: 1,
            kind: EntryKind::Variable,
            let begins: String = leads.trim_end_matches(':').chars().take(40).collect();
            let capital = verb[..1].to_uppercase() + &verb[1..];
            let d = (checked.decls.iter())
            let e = d
            let leads = advice.lines().next().unwrap_or_default();
            let lines = crate::report::laid_out(&message, AROUND);
            let Mismatch::OfATerm { actual, .. } = &**finding else {
            let name = format!("t{k}");
            let Some(Matter::TypeMismatch(finding)) = e.message.matter() else {
            message.advice().map(antt_syntax::parts),
            message.advice_may_not_bear(),
            message.finding()
            name: Some(name(n)),
            one: self.t("suc m"),
            other: self.t("m"),
            path: Some(Vec::new()),
            reason: Reason(Vec::new()),
            reason: Reason(Vec::new()),
            s.matter.of_a_match().is_none(),
            scrutinee: self.t("n"),
            sides,
            sides,
            stands: None,
            stands: Some(Stands {
            target: self.t("suc m"),
            text += &format!(
            ty: self.t("ℕ"),
            ty: self.t(ty),
            ty: Some(self.t("Bool")),
            ty: Some(self.t("ℕ")),
            ty: Some(self.t("ℕ")),
            value: self.t(value),
            with_no_of.contains(&code),
            wrong("its advice begins with a capital");
            wrong("its advice ends in a full stop");
            wrong(&format!(
            {
            }
            }
            }
            }),
            }),
            }),
            };
            };
        "declare", "write", "state", "take", "name", "match", "make", "give", "recurse", "pass",
        "put", "annotate", "let",
        "the words differ from {} (ANTT_BLESS_MATCHES_WORDS=1 renews it: read the diff), first at line {}:\n  golden: {}\n  now:    {}",
        "The words of a match's refusals, on samples built by hand: crates/antt-elab/src/tests/matches_words/{group}.rs; matches_words.rs beside that folder says how to renew this file.\n"
        ) {
        );
        );
        );
        .join(format!("src/tests/matches_words/{group}.golden.txt"));
        advice,
        arguments: columns,
        assert_eq!(
        at + 1,
        at: place(),
        at: place(),
        Box::new(ComparedAt {
        Box::new(ComparedAt {
        Box::new(Equation {
        Box::new(NotBefore {
        Box::new(NotBefore {
        Box::new(self.entry(n))
        Box::new(Valued {
        callee: callee.map(declared),
        constructor: declared(c),
        cubes::samples(&s),
        Entry {
        Entry {
        equations::samples(&s),
        false,
        faults::samples(&s),
        for (k, print) in PRINTS.iter().enumerate() {
        for verb in imperatives {
        golden.display(),
        head: head.map(declared),
        holds,
        if advice.ends_with('.') {
        if advice.starts_with(char::is_uppercase) {
        if has != s.advice {
        if has == Advice::Bears {
        implicit: None,
        label,
        label,
        let (code, shows) = (s.matter.code(), s.shows);
        let (code, shows) = (s.matter.code(), s.shows);
        let (plain, unary, binary) = (
        let advice = message.advice().map(antt_syntax::parts);
        let checked = antt_terms::with_large_stack(move |stack| {
        let code = s.matter.code();
        let finding = message.finding();
        let harvest = PRINTS.iter().enumerate().map(|(k, print)| {
        let has = match (&advice, message.advice_may_not_bear()) {
        let message = Message::of(s.matter);
        let message = Message::of(s.matter);
        let mut text = "data Stop : Type 0 where\n  stop : Stop\n\n".to_string();
        let mut wrong = |what: &str| amiss.push(format!("{code} ({shows}): {what}"));
        let sides = Sides::Demanded {
        let sides = Sides::EitherWay {
        let Some(advice) = advice else { continue };
        let text: &'static str = Box::leak(text.into_boxed_str());
        match (
        matter: finding.into(),
        name: Some(name(n)),
        None,
        number,
        operator: false,
        operator: false,
        parts,
        pinned.lines().nth(at).unwrap_or("(the end)"),
        places,
        recursion::samples(&s),
        return;
        self.0
        shows,
        Some(&format!("scratch.T.{spelled}")),
        spelled.to_string(),
        std::fs::write(&golden, &text).expect("the golden is written");
        Terms(harvest.collect())
        text += &format!(
        text == pinned,
        text.lines().nth(at).unwrap_or("(the end)"),
        tree::samples(&s),
        written: quoted(written),
        written_as: Form::Clauses,
        written_as: Form::LocalElim,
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
        })
        })
        })
        })
        })
        });
        });
        };
        };
        };
    "a",
    "Bool",
    "false",
    "Fin (suc n)",
    "fs n i",
    "fz n",
    "g a",
    "k x",
    "m",
    "n",
    "suc a",
    "suc m",
    "T b",
    "true",
    "zero",
    "φ",
    "ψ",
    "ℕ × ℕ",
    "ℕ → ℕ",
    "ℕ",
    )
    );
    );
    .collect();
    .flatten()
    .into_iter()
    // (it stood before this compiler, and keeps the fields that it had)
    /// `suc m` = `n` at `ℕ`: two sides that differ, so that a swap shows.
    /// A no of "lives before `before`", which hangs on `first`, once that has been sought.
    /// A no of "lives before `before`", which hangs on `first`.
    /// An entry that stands at a pattern place of argument `argument`: that argument whole, or a part of its pattern; named by the text, or not.
    /// antt is at fault, or could not tell, or no remedy is known
    /// which arm it shows, for the golden's reader
    ]
    ];
    advice: Advice,
    Asked, CODES, Call, Clause, ComparedAt, Entry, EntryKind, Equation, Form, HangsOn, NotBefore,
    assert!(
    assert!(amiss.is_empty(), "\n{}", amiss.join("\n"));
    assert_eq!(built, listed);
    at(SkeletonHolds::Con {
    at(SkeletonHolds::Variable {
    Bears,
    Box::new(Asked { rule, premise })
    Box::new(Call {
    Box::new(Of {
    Box::new(Of {
    Clause {
    fn boxed(&self, n: &str) -> Box<Entry> {
    fn demanded(&self) -> Box<ComparedAt> {
    fn either_way(&self) -> Box<ComparedAt> {
    fn entry(&self, n: &str) -> Entry {
    fn equation(&self) -> Box<Equation> {
    fn harvested() -> Terms {
    fn not_before(&self, before: &str, first: Option<&str>) -> Box<NotBefore> {
    fn not_before_of(&self, before: Entry, first: Entry) -> Box<NotBefore> {
    fn standing(&self, n: &str, argument: u32, whole: bool, named_in_the_text: bool) -> Entry {
    fn t(&self, print: &str) -> ShownTerm {
    fn valued(&self, value: &str, ty: &str) -> Box<Valued> {
    for s in &samples {
    for s in samples {
    for s in samples {
    if std::env::var_os("ANTT_BLESS_MATCHES_WORDS").is_some() {
    let at = differs.unwrap_or_else(|| text.lines().count().min(pinned.lines().count()));
    let built: BTreeSet<&str> = samples.iter().map(|s| s.matter.code()).collect();
    let differs = (text.lines().zip(pinned.lines())).position(|(new, old)| new != old);
    let golden = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let imperatives = [
    let label = skeleton(None, 1, vec![con("suc", 1), var("n")]);
    let label = skeleton(Some("f"), 2, vec![var("a"), con("suc", 1), var("n")]);
    let listed: BTreeSet<&str> = CODES.iter().copied().collect();
    let mut amiss = Vec::new();
    let mut text = format!(
    let pinned = std::fs::read_to_string(&golden).unwrap_or_default();
    let s = Terms::harvested();
    let samples: Vec<Sample> = [
    let with_no_of = ["mutual-functions-in-different-universes"];
    matter: Matter,
    MayNotBear,
    NamedItem::made(
    NamedItem::made(None, None, spelled.to_string(), false)
    None,
    Of, Premise, Rule, Sides, Skeleton, SkeletonHolds, SkeletonPlace, Stands, TypeOrValue, Valued,
    Quoted::of_the_source(Some(text.to_string()))
    Sample {
    shows: &'static str,
    Skeleton {
    SkeletonPlace {
    Span::new(2, 6)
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
    }
    })
    })
    })
    })
    })
#[derive(Clone, Copy, PartialEq, Debug)]
#[test]
// ---------------------------------------------------------------- the samples' data
// ---------------------------------------------------------------- the tests
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! [`CODES`], and one more for each arm that changes the words. Each is held to the form of a refusal's words, and every sentence is pinned in a golden text, so that a reader sees each once
//! and a later change of a word shows in a diff. The samples lie in five files under `matches_words/`, by the specification's sections, each with its golden beside it; here is what they share.
//! command's lines put advice that bears FIRST (`report::laid_out`), so the first line, of `report::LINE` characters, says the kind, the place and what to write; and so such advice
//! stands by itself: it names what it speaks of, and does not point back to a sentence that comes after it ("that argument", "take it out").
//! THE FORM. The finding says what cannot be done, why, and last where; it has no imperative. What to write is the advice: one imperative clause, with no capital and no full stop. The
//! The words of a match's refusals (the matches specification, 18.8, test 2): what no text draws is shown here. One finding is built BY HAND for each code of
//! To renew the goldens: `ANTT_BLESS_MATCHES_WORDS=1 cargo test -p antt-elab --lib matches_words`; then READ THE DIFF.
/// `elim (suc n)`: a case of an `elim` expression.
/// `f a (suc n)`, by clauses.
/// `Stop`, but this has type `…`". Every name in a print is a variable of that text, over `Type 0`, so a print may read like a value.
/// A call of `callee`; none: a hypothesis's name in an `elim` expression.
/// A declared thing's.
/// A variable's name, as a message's terms show it.
/// Every code is shown in one of the five files, and nothing else is: so a code that is added must be shown too. Each is a match's refusal by the field, not by its code's first letters.
/// Every sentence of `samples`, for a reader, and so that a changed word shows in a diff: held to the golden text `matches_words/{group}.golden.txt`.
/// Holds each of `samples` to the form of a refusal's words (the head of this file).
/// The terms that the samples show, by their prints. A shown term is a copy of a core term, which no hand can build: each is HARVESTED from a small text that is refused with "expected type
/// What a sample's words are to have.
/// What the command puts before a message on its first line: the kind and the place. (A long kind and a long path.)
];
const AROUND: usize = "error[IndexEquationNotSolved] src/Some/Module.antt:123:45: ".len();
const PRINTS: &[&str] = &[
enum Advice {
fn asked(rule: Rule, premise: Premise) -> Box<Asked> {
fn at(holds: SkeletonHolds) -> SkeletonPlace {
fn call(written: &str, callee: Option<&str>) -> Box<Call> {
fn clause(number: u32) -> Clause {
fn con(c: &str, parts: u32) -> SkeletonPlace {
fn declared(spelled: &str) -> NamedItem {
fn every_code_of_a_match_is_built_and_no_other() {
fn held_to_the_form(samples: Vec<Sample>) {
fn name(spelled: &str) -> NamedItem {
fn of_an_elim() -> Box<Of> {
fn of_f() -> Box<Of> {
fn pinned(group: &str, samples: Vec<Sample>) {
fn place() -> Span {
fn quoted(text: &str) -> Quoted {
fn sample(shows: &'static str, advice: Advice, finding: impl Into<Matter>) -> Sample {
fn skeleton(head: Option<&str>, columns: u32, places: Vec<SkeletonPlace>) -> Skeleton {
fn var(n: &str) -> SkeletonPlace {
impl Terms {
mod cubes;
mod equations;
mod faults;
mod recursion;
mod tree;
struct Sample {
struct Terms(BTreeMap<&'static str, ShownTerm>);
use crate::matter::matches::{
use crate::matter::reason::Reason;
use crate::matter::type_mismatch::Finding as Mismatch;
use crate::matter::{Matter, NamedItem, Quoted, ShownTerm};
use crate::message::{Message, antt_syntax};
use crate::session::{CheckOptions, check_file_with};
use crate::span::Span;
use std::collections::{BTreeMap, BTreeSet};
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
}
}
};
