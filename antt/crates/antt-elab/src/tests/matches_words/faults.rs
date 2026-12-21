// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt's own faults (18.4): samples of what is told of them.

use super::{Advice, Sample, Terms, clause, declared, name, of_f, sample};
use super::{held_to_the_form, pinned};
use crate::matter::HeldMessage;
use crate::matter::internal::Finding as Internal;
use crate::matter::matches::{Client, Derived, Invariant};

pub(super) fn samples(s: &Terms) -> Vec<Sample> {
    use Advice::None as NoAdvice;
    let refusal = HeldMessage::of(
        crate::elab::error::ElabErrorKind::TypeMismatch,
        crate::m![crate::message::words("the kernel's own sentence")].into(),
    );
    let broken = |invariant: Invariant| Internal::MatchInternalStateBreaksAnInvariant {
        of: of_f(),
        invariant,
        state: Vec::new(),
    };
    vec![
        sample(
            "",
            NoAdvice,
            Internal::MatchInternalRejectedByTheKernel {
                of: of_f(),
                asked: None,
                state: Vec::new(),
                refusal,
            },
        ),
        sample("the telescope", NoAdvice, broken(Invariant::Telescope)),
        sample(
            "a name that has left",
            NoAdvice,
            broken(Invariant::NamesWhatHasLeft),
        ),
        sample("the slots", NoAdvice, broken(Invariant::Slots)),
        sample("the order", NoAdvice, broken(Invariant::Order)),
        sample(
            "",
            NoAdvice,
            Internal::MatchInternalNoWitnessFound {
                of: of_f(),
                value: s.valued("g a", "ℕ"),
                before: s.boxed("n"),
                client: Client::Solution,
                part: s.valued("a", "ℕ"),
                headed_by: None,
            },
        ),
        sample(
            "",
            NoAdvice,
            Internal::MatchInternalWitnessNamesWhatItAvoids {
                of: of_f(),
                witness: s.valued("g a", "ℕ"),
                names: s.boxed("a"),
            },
        ),
