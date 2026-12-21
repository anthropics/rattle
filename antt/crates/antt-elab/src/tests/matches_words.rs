// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of a match's refusals (the matches specification, 18.8, test 2): what no text draws is shown here. One finding is built BY HAND for each code of
//! [`CODES`], and one more for each arm that changes the words. Each is held to the form of a refusal's words, and every sentence is pinned in a golden text, so that a reader sees each once
//! and a later change of a word shows in a diff. The samples lie in five files under `matches_words/`, by the specification's sections, each with its golden beside it; here is what they share.
//!
//! THE FORM. The finding says what cannot be done, why, and last where; it has no imperative. What to write is the advice: one imperative clause, with no capital and no full stop. The
//! command's lines put advice that bears FIRST (`report::laid_out`), so the first line, of `report::LINE` characters, says the kind, the place and what to write; and so such advice
//! stands by itself: it names what it speaks of, and does not point back to a sentence that comes after it ("that argument", "take it out").
//!
//! To renew the goldens: `ANTT_BLESS_MATCHES_WORDS=1 cargo test -p antt-elab --lib matches_words`; then READ THE DIFF.

use std::collections::{BTreeMap, BTreeSet};

use crate::matter::matches::{
    Asked, CODES, Call, Clause, ComparedAt, Entry, EntryKind, Equation, Form, HangsOn, NotBefore,
    Of, Premise, Rule, Sides, Skeleton, SkeletonHolds, SkeletonPlace, Stands, TypeOrValue, Valued,
};
use crate::matter::reason::Reason;
use crate::matter::type_mismatch::Finding as Mismatch;
use crate::matter::{Matter, NamedItem, Quoted, ShownTerm};
use crate::message::{Message, antt_syntax};
use crate::session::{CheckOptions, check_file_with};
use crate::span::Span;

mod cubes;
mod equations;
mod faults;
mod recursion;
mod tree;

// ---------------------------------------------------------------- the samples' data

/// The terms that the samples show, by their prints. A shown term is a copy of a core term, which no hand can build: each is HARVESTED from a small text that is refused with "expected type
/// `Stop`, but this has type `…`". Every name in a print is a variable of that text, over `Type 0`, so a print may read like a value.
const PRINTS: &[&str] = &[
    "ℕ",
    "Bool",
    "a",
    "suc a",
    "m",
    "suc m",
    "n",
    "k x",
    "g a",
    "fz n",
    "fs n i",
    "Fin (suc n)",
    "true",
    "false",
    "zero",
    "φ",
    "ψ",
    "ℕ × ℕ",
    "ℕ → ℕ",
    "T b",
];

struct Terms(BTreeMap<&'static str, ShownTerm>);

impl Terms {
    fn harvested() -> Terms {
        let (plain, unary, binary) = (
            "ℕ Bool a b i m n x true false zero φ ψ",
            "suc g k fz Fin T",
            "fs",
        );
        let mut text = "data Stop : Type 0 where\n  stop : Stop\n\n".to_string();
        for (k, print) in PRINTS.iter().enumerate() {
            text += &format!(
                "t{k} : ({plain} : Type 0) ({unary} : Type 0 → Type 0) ({binary} : Type 0 → Type 0 → Type 0) → ({print}) → Stop\n\
                 t{k} {plain} {unary} {binary} w = w\n\n"
            );
        }
        let text: &'static str = Box::leak(text.into_boxed_str());
        let checked = antt_terms::with_large_stack(move |stack| {
            check_file_with(text, CheckOptions::on(stack))
        });
        let harvest = PRINTS.iter().enumerate().map(|(k, print)| {
            let name = format!("t{k}");
            let d = (checked.decls.iter())
                .find(|d| d.name == name)
                .expect("declared");
            let e = d
                .errors
                .first()
                .unwrap_or_else(|| panic!("{name} is admitted"));
            let Some(Matter::TypeMismatch(finding)) = e.message.matter() else {
                panic!("{name}: {}", e.words())
            };
            let Mismatch::OfATerm { actual, .. } = &**finding else {
                panic!("{name}: {finding:?}")
            };
            assert_eq!(antt_syntax::part(&actual.part()), *print, "{name}");
            (*print, actual.clone())
        });
        Terms(harvest.collect())
    }

    fn t(&self, print: &str) -> ShownTerm {
        self.0
            .get(print)
            .unwrap_or_else(|| panic!("no sample prints `{print}`: add it to PRINTS"))
            .clone()
    }

    fn valued(&self, value: &str, ty: &str) -> Box<Valued> {
        Box::new(Valued {
            value: self.t(value),
            ty: self.t(ty),
        })
    }

    fn entry(&self, n: &str) -> Entry {
        Entry {
            name: Some(name(n)),
            ty: Some(self.t("ℕ")),
            kind: EntryKind::Variable,
            stands: None,
        }
    }

    /// An entry that stands at a pattern place of argument `argument`: that argument whole, or a part of its pattern; named by the text, or not.
    fn standing(&self, n: &str, argument: u32, whole: bool, named_in_the_text: bool) -> Entry {
        Entry {
            stands: Some(Stands {
                argument,
                whole,
                named_in_the_text,
                part_of: None,
            }),
            ..self.entry(n)
        }
    }

    /// A no of "lives before `before`", which hangs on `first`.
    fn not_before_of(&self, before: Entry, first: Entry) -> Box<NotBefore> {
        Box::new(NotBefore {
            before,
            hangs_on: Some(HangsOn {
                entry: first,
                typed_over_before: false,
            }),
            ..*self.not_before("a", None)
        })
    }

    fn boxed(&self, n: &str) -> Box<Entry> {
        Box::new(self.entry(n))
    }

    /// `suc m` = `n` at `ℕ`: two sides that differ, so that a swap shows.
    fn equation(&self) -> Box<Equation> {
        Box::new(Equation {
            ty: self.t("ℕ"),
            target: self.t("suc m"),
            scrutinee: self.t("n"),
            index: 1,
            path: Some(Vec::new()),
        })
    }

    fn demanded(&self) -> Box<ComparedAt> {
        let sides = Sides::Demanded {
            expected: self.t("true"),
            actual: self.t("false"),
        };
        Box::new(ComparedAt {
            sides,
            ty: Some(self.t("Bool")),
            reason: Reason(Vec::new()),
        })
    }

    fn either_way(&self) -> Box<ComparedAt> {
        let sides = Sides::EitherWay {
            one: self.t("suc m"),
            other: self.t("m"),
        };
        Box::new(ComparedAt {
            sides,
            ty: Some(self.t("ℕ")),
            reason: Reason(Vec::new()),
        })
    }

    /// A no of "lives before `before`", which hangs on `first`, once that has been sought.
    fn not_before(&self, before: &str, first: Option<&str>) -> Box<NotBefore> {
        Box::new(NotBefore {
            asked_of: TypeOrValue::Value,
            compared: *self.either_way(),
            before: self.entry(before),
            asked: *asked(Rule::Binder, Premise::OtherSide),
            hangs_on: first.map(|n| HangsOn {
                entry: self.entry(n),
                typed_over_before: false,
            }),
        })
    }
}

/// A variable's name, as a message's terms show it.
fn name(spelled: &str) -> NamedItem {
    NamedItem::made(None, None, spelled.to_string(), false)
}

/// A declared thing's.
fn declared(spelled: &str) -> NamedItem {
    NamedItem::made(
        Some(&format!("scratch.T.{spelled}")),
        None,
        spelled.to_string(),
        false,
    )
}

fn quoted(text: &str) -> Quoted {
    Quoted::of_the_source(Some(text.to_string()))
}

fn place() -> Span {
    Span::new(2, 6)
}

fn asked(rule: Rule, premise: Premise) -> Box<Asked> {
    Box::new(Asked { rule, premise })
}

fn clause(number: u32) -> Clause {
    Clause {
        at: place(),
        number,
