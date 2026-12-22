







                            .expect("a bound name")
                            .iter()
                            .position(|&x| x == f)
                            .rev()
                        ":{}",
                        .extend(self.words.pop().and_then(|x| x.split([':', '=']).next()));
                        self.scope
                    && !matches!(self.words.last(), Some(&"("))
                    )
                    .map_or_else(|| x.rsplit('=').next().unwrap_or(x).into(), |it| from(it.1));
                    .split_once(':')
                    format!(
                    let ix = self.scope.iter().rev().position(|&x| x == head);
                    Name(0)
                    Node::App(b.var(ix.expect("a bound name") as u32), &k)
                    self.b.name(x.as_bytes())
                    self.scope
                b.named(node, &names)
                let (bound, body) = (self.scope.len() - outer, self.term());
                let (i, o, l) = (b.var(0), b.mk(Node::Zero), b.mk(Node::One));
                let f = b.mk(Node::Def(DefId(u32::from(head == "IsContr")), level));
                let faces = [[b.mk(Node::Eq(i, o)), k[1]], [b.mk(Node::Eq(i, l)), k[2]]];
                let from = |f| {
                let ix = self.scope.iter().rev().position(|&x| x == word);
                let level = b.identity(1);
                let outer = self.scope.len();
                let x = x
                names.push(if x == "_" {
                Node::App(f, &k)
                Node::Var(ix.expect("a bound name") as u32)
                None => {
                return b.mk(Node::Ext(1, k[0], &faces));
                return body;
                self.bound = bound as u32;
                self.scope.pop();
                self.scope.truncate(outer);
                self.words.pop();
                Some(op) => Node::Prim(op as u32, &k),
                while self.words[self.words.len() - 2] != "]"
                {
                }
                }
                } else {
                });
                };
            "(" => return self.former(),
            "*" => Node::Star,
            "," => Node::Rec(pair, &k),
            ".0" => Node::Proj(k[0], zero),
            ".1" => Node::Proj(k[0], one),
            "0" => Node::Zero,
            "1" => Node::One,
            "=" => Node::Eq(k[0], k[1]),
            "@" => Node::ExtApp(k[0], &k[1..]),
            "[" => {
            "app" => Node::App(k[0], &k[1..]),
            "box" => Node::Box(four(), k[4..].as_chunks().0),
            "cap" => Node::Cap(four(), k[4..].as_chunks().0),
            "coe" => Node::Coe(four()),
            "fcoe" => Node::FCoe(four()),
            "Fiber" | "IsContr" => {
            "hcom" => Node::HCom(four(), k[4..].as_chunks().0),
            "let" => Node::Let(b.mk(Node::Star), k[0], k[1]),
            "Path" => {
            "U" => Node::Type(self.b.level_param(0)),
            "vin" => Node::VIn(*k.first_chunk().expect("six kids")),
            "vproj" => Node::VProj(*k.first_chunk().expect("five kids")),
            "×" => Node::RecTy(pair, &k),
            "λ" => return b.lams(self.bound, k[0]),
            "Π" => return b.pi(names[0], k[0], k[1]),
            "⟨⟩" => Node::ExtLam(k[0]),
            _ => b.mk(node),
            _ => match Prim::WORDS.iter().position(|&p| p == head) {
            _ => {
            body: Body::Defined(body),
            decl: Decl::Def(def),
            face: Default::default(),
            flags: g.terms.flags(ty) | g.terms.flags(body),
            gift: Default::default(),
            if let [.., x, "["] = self.words[..] {
            k.push(self.term());
            levels: 1,
            mentions: Default::default(),
            native: 0.into(),
            Node::Coe(_) | Node::FCoe(_) | Node::HCom(..) | Node::Cap(..) | Node::Box(..) => {
            outer: u32::MAX.into(),
            rank: id.into(),
            self.scope.push("");
            ty,
            }
            }
            }
            }
            }
            }
            },
        "(λ [A B (× (Π A [_ B]) [f (Π B [b (IsContr (Fiber A B f b))])])])",
        "(λ [A B f b (× A [a (Path B (f a) b)])])",
        "(λ [C (× C [x (Π C [c (Path C c x)])])])",
        "(Π U [A (Π U [B (Π (Π A [_ B]) [f (Π B [b U])])])])",
        "(Π U [A (Π U [B U])])",
        "(Π U [C U])",
        "Prim.Equiv",
        "Prim.Fiber",
        "Prim.IsContr",
        .fold(text.to_string(), |t, p| t.replace(p, &format!(" {p} ")));
        .iter()
        b,
        bound: 0,
        g.put(g.new_id(), item);
        if head == "Path" {
        let (mut k, mut names) = (Vec::new(), Vec::new());
        let (ty, body) = (read(g, pen, "", ty), read(g, pen, "", body));
        let (zero, one) = (b.name(b"0"), b.name(b"1"));
        let b = &mut self.b;
        let def = Def {
        let four = || *k.first_chunk().expect("four kids");
        let head = self.words.pop().expect("a head");
        let item = Item {
        let node = match head {
        let node = match word {
        let pair = b.labels(&[zero, one]);
        let word = self.words.pop().expect("a term");
        match node {
        scope,
        self.b.mk(node)
        self.words.pop();
        while self.words.last() != Some(&")") {
        words,
        }
        }
        }
        };
        };
        };
        };
    .term()
    /// how many variables the last `[…]` bound
    [
    [
    [
    ],
    ],
    ],
    b: Builder<'b>,
    bound: u32,
    fn former(&mut self) -> Tm {
    fn term(&mut self) -> Tm {
    for (id, [_, ty, body]) in (0u32..).zip(BUILT_IN) {
    let b = g.terms.build(pen);
    let scope = params.split_whitespace().collect();
    let spaced = ["(", ")", "[", "]"]
    let words = spaced.split_whitespace().rev().collect();
    Reader {
    scope: Vec<&'a str>,
    words: Vec<&'a str>,
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `(head kid …)`, the kids in the order of [`Node`]; `[x … t]` is t under more variables; a line's
//! and no [`Prim`]'s is a variable, applied to the kids.
//! dimension is shown as `x`, of `x=y` as `y`, of `x:L` as that of the line L. A head that is no former's word
//! Terms written as text: the built-in items and the right sides of the Kan rules.
/// The equivalence structure (theory-universe.md, 15.1): name, type, body.
/// The term that `text` denotes under the variables `params`, the first outermost.
];
impl Reader<'_, '_> {
pub const BUILT_IN: [[&str; 3]; 3] = [
pub(crate) fn put_built_in(g: &Globals, pen: &mut Pen) {
pub(crate) fn read(g: &Globals, pen: &mut Pen, params: &str, text: &str) -> Tm {
struct Reader<'a, 'b> {
use crate::globals::{Body, Decl, Def, DefId, Globals, Item};
use crate::kan::Prim;
use crate::term::{Builder, Name, Node, Pen, Tm};
}
}
}
}
