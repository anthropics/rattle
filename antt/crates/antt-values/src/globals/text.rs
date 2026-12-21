// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms written as text: the built-in items and the right sides of the Kan rules.
//!
//! `(head kid …)`, the kids in the order of [`Node`]; `[x … t]` is t under more variables; a line's
//! dimension is shown as `x`, of `x=y` as `y`, of `x:L` as that of the line L. A head that is no former's word
//! and no [`Prim`]'s is a variable, applied to the kids.

use crate::globals::{Body, Decl, Def, DefId, Globals, Item};
use crate::kan::Prim;
use crate::term::{Builder, Name, Node, Pen, Tm};

struct Reader<'a, 'b> {
    b: Builder<'b>,
    words: Vec<&'a str>,
    scope: Vec<&'a str>,
    /// how many variables the last `[…]` bound
    bound: u32,
}

/// The term that `text` denotes under the variables `params`, the first outermost.
pub(crate) fn read(g: &Globals, pen: &mut Pen, params: &str, text: &str) -> Tm {
    let spaced = ["(", ")", "[", "]"]
        .iter()
        .fold(text.to_string(), |t, p| t.replace(p, &format!(" {p} ")));
    let words = spaced.split_whitespace().rev().collect();
    let scope = params.split_whitespace().collect();
    let b = g.terms.build(pen);
    Reader {
        b,
        words,
        scope,
        bound: 0,
    }
    .term()
}

impl Reader<'_, '_> {
    fn term(&mut self) -> Tm {
        let word = self.words.pop().expect("a term");
        let node = match word {
            "(" => return self.former(),
            "[" => {
                let outer = self.scope.len();
                while self.words[self.words.len() - 2] != "]"
                    && !matches!(self.words.last(), Some(&"("))
                {
                    self.scope
                        .extend(self.words.pop().and_then(|x| x.split([':', '=']).next()));
                }
                let (bound, body) = (self.scope.len() - outer, self.term());
                self.scope.truncate(outer);
                self.bound = bound as u32;
                self.words.pop();
                return body;
            }
            "0" => Node::Zero,
            "1" => Node::One,
            "*" => Node::Star,
            "U" => Node::Type(self.b.level_param(0)),
            _ => {
                let ix = self.scope.iter().rev().position(|&x| x == word);
                Node::Var(ix.expect("a bound name") as u32)
            }
        };
        self.b.mk(node)
    }

    fn former(&mut self) -> Tm {
        let head = self.words.pop().expect("a head");
        if head == "Path" {
            self.scope.push("");
        }
        let (mut k, mut names) = (Vec::new(), Vec::new());
        while self.words.last() != Some(&")") {
            if let [.., x, "["] = self.words[..] {
                let from = |f| {
                    format!(
                        ":{}",
                        self.scope
                            .iter()
                            .rev()
                            .position(|&x| x == f)
                            .expect("a bound name")
                    )
                };
                let x = x
                    .split_once(':')
                    .map_or_else(|| x.rsplit('=').next().unwrap_or(x).into(), |it| from(it.1));
                names.push(if x == "_" {
                    Name(0)
                } else {
                    self.b.name(x.as_bytes())
                });
