








                            at: self.show(cx, ty),
                        let it = NumeralTooLarge::WrittenOutInConstructors {
                        return Err(it.at(at));
                        };
                    '0' => '\0',
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    _ => {
                    expected,
                    expected,
                    Ok(n @ ..=MOST) => Some(self.successors(cons, n)),
                    other => other,
                    undetermined,
                    undetermined,
                    }
                [c] => Some(self.mk(Node::Char(c))),
                _ => None,
                chars = rest.chars();
                chars.next();
                code.and_then(char::from_u32).expect("a scalar value")
                false => CannotInfer::NumeralAtAnOpenType {
                let (digits, rest) = chars.as_str()[2..].split_once('}').expect("an escape");
                let code = u32::from_str_radix(digits, 16).ok();
                let text = self.m.out().name(unquoted(written).as_bytes());
                match escaped {
                None => None,
                None => self.mk(Node::Con(zero, &[])),
                Some(&t) => self.mk(Node::Con(suc, &[t])),
                Some(cons) => match written.parse() {
                Some(self.mk(Node::Str(text)))
                true => CannotInfer::QuotedTextAtAnOpenType {
                }
                },
                },
                },
            ('\\', Some('u')) => {
            ('\\', Some(escaped)) => {
            (false, None) => TypeMismatch::NumeralHasNoMeaning { expected },
            (false, Some(_)) => TypeMismatch::NotALiteralOfTheExtension { expected },
            (None, false) => match data.and_then(|d| self.unary(d)) {
            (Some(Extension::Char), true) => match Vec::from_iter(unquoted(written).chars())[..] {
            (Some(Extension::Nat), false) => Some(self.m.numeral_node(written)),
            (Some(Extension::String), true) => {
            (true, _) => TypeMismatch::QuotedTextHasNoMeaning { expected },
            .at(at));
            _ => c,
            _ => None,
            _ => None,
            _ => None,
            _ => unreachable!(),
            _ if !plain || a.dims + b.dims > 0 => None,
            _ if a.fields.is_empty() && own(&b.fields) => Some([first, second]),
            _ if b.fields.is_empty() && own(&a.fields) => Some([second, first]),
            all.push(match all.last() {
            let expected = self.show(cx, ty);
            return Err(match quoted {
            return None;
            return Ok(Out::term(tm));
            Text::End(one) => (if one { "1" } else { "0" }, false),
            Text::Numeral(digits) => (self.tree.name(digits), false),
            Text::Text(text) => (self.tree.name(text), true),
            View::Data(d, ..) => Some(d),
            }
            }
            }
            }
            });
            },
            },
        .at(at))
        all.push(match (c, chars.clone().next()) {
        Err(match (quoted, bound) {
        if let Some(tm) = tm {
        if let Some(undetermined) = self.m.blocker(head).map(told::blank) {
        it
        let ([sort], [a, b]) = (&*data.sorts, &*data.cons) else {
        let (at, head) = (self.tree.at(e), self.m.former(ty));
        let (looks, wire) = (self.looks, self.m.outer_id(d.0).1);
        let (written, quoted) = match self.tree[e] {
        let [first, second] = [0, 1].map(|k| ConId(data.first_con.0 + k));
        let ask = |x| looks.literals(x).map(|it| it.data);
        let bound = data.and_then(|d| self.extension_of(d));
        let data = match self.m.view(head) {
        let data = self.m.data(d);
        let expected = self.show(cx, ty);
        let it = all[n as usize];
        let k = bound.position(|(it, x)| *it.get_or_insert_with(|| ask(x)) == Some(wire))?;
        let mut all = self.records.unary.remove(&suc).unwrap_or_default();
        let mut bound = self.records.bound.iter_mut().zip(["nat", "char", "string"]);
        let own = |f: &[Field]| matches!(f, [Field::Rec { doms, .. }] if doms.is_empty());
        let plain = data.levels == 0 && data.params.is_empty() && sort.indices.is_empty();
        let tm = match (bound, quoted) {
        match () {
        self.at_its_head(cx, e, goal.ty, move |el| el.literal(cx, e, goal.ty))
        self.m.meter.walk(n.saturating_sub(all.len() as u64));
        self.records.unary.insert(suc, all);
        Some([Extension::Nat, Extension::Char, Extension::String][k])
        while all.len() as u64 <= n {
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
    /// A literal against a type (s4 §4.5).
    /// The extension whose literals inhabit the declaration.
    /// Zero and successor, if the declaration is shaped like the natural numbers.
    all
    fn extension_of(&mut self, d: DataId) -> Option<Extension> {
    fn literal(&mut self, cx: Cx, e: TmId, ty: Val) -> Res<Out> {
    fn successors(&mut self, [zero, suc]: [ConId; 2], n: u64) -> Tm {
    fn unary(&mut self, d: DataId) -> Option<[ConId; 2]> {
    let (mut all, mut chars) = (String::new(), written[1..written.len() - 1].chars());
    pub fn check_literal(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    while let Some(c) = chars.next() {
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Numerals and quoted texts (s4 §4.5).
/// The largest numeral that is written out in constructors.
/// What a quoted text in its one spelling denotes.
const MOST: u64 = 700_000;
fn unquoted(written: &str) -> String {
impl El<'_, '_> {
use antt_tree::finding::{CannotInfer, NumeralTooLarge, TypeMismatch};
use antt_tree::syntax::{Tm as Text, TmId};
use antt_values::globals::{Extension, Field};
use antt_values::{ConId, DataId, Node, Tm, Val, View};
use crate::{Cx, El, Goal, Out, Res, told};
}
}
