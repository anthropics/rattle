// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numerals and quoted texts (s4 §4.5).

use crate::{Cx, El, Goal, Out, Res, told};
use antt_tree::finding::{CannotInfer, NumeralTooLarge, TypeMismatch};
use antt_tree::syntax::{Tm as Text, TmId};
use antt_values::globals::{Extension, Field};
use antt_values::{ConId, DataId, Node, Tm, Val, View};

/// The largest numeral that is written out in constructors.
const MOST: u64 = 700_000;

/// What a quoted text in its one spelling denotes.
fn unquoted(written: &str) -> String {
    let (mut all, mut chars) = (String::new(), written[1..written.len() - 1].chars());
    while let Some(c) = chars.next() {
        all.push(match (c, chars.clone().next()) {
            ('\\', Some('u')) => {
                let (digits, rest) = chars.as_str()[2..].split_once('}').expect("an escape");
                chars = rest.chars();
                let code = u32::from_str_radix(digits, 16).ok();
                code.and_then(char::from_u32).expect("a scalar value")
            }
            ('\\', Some(escaped)) => {
                chars.next();
                match escaped {
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    '0' => '\0',
                    other => other,
                }
            }
            _ => c,
        });
    }
    all
}

impl El<'_, '_> {
    /// A literal against a type (s4 §4.5).
    pub fn check_literal(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        self.at_its_head(cx, e, goal.ty, move |el| el.literal(cx, e, goal.ty))
    }

    fn literal(&mut self, cx: Cx, e: TmId, ty: Val) -> Res<Out> {
        let (at, head) = (self.tree.at(e), self.m.former(ty));
        let (written, quoted) = match self.tree[e] {
            Text::End(one) => (if one { "1" } else { "0" }, false),
            Text::Numeral(digits) => (self.tree.name(digits), false),
            Text::Text(text) => (self.tree.name(text), true),
            _ => unreachable!(),
        };
        if let Some(undetermined) = self.m.blocker(head).map(told::blank) {
            let expected = self.show(cx, ty);
            return Err(match quoted {
                true => CannotInfer::QuotedTextAtAnOpenType {
                    expected,
                    undetermined,
                },
                false => CannotInfer::NumeralAtAnOpenType {
                    expected,
                    undetermined,
                },
            }
            .at(at));
        }
        let data = match self.m.view(head) {
            View::Data(d, ..) => Some(d),
            _ => None,
        };
        let bound = data.and_then(|d| self.extension_of(d));
        let tm = match (bound, quoted) {
