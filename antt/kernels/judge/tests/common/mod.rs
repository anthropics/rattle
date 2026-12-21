// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Core text, read as far as the tests need it, and sent through the door.

use antt_judge::Kernel;
use num_bigint::BigUint;
use std::collections::HashMap;

/// A node: its tag, what stands before the children, whether they are counted, and the children.
struct T(u8, Vec<Op>, bool, Vec<T>);

enum Op {
    Number(u64),
    Name(String),
    /// a number, over a parameter's place if there is one
    Level(u64, Option<u64>),
    Bytes(Vec<u8>),
}
use Op::*;

fn plain(tag: u8, kids: impl Into<Vec<T>>) -> T {
    T(tag, vec![], false, kids.into())
}

fn run(tag: u8, kids: Vec<T>) -> T {
    T(tag, vec![], true, kids)
}

fn named(tag: u8, name: &str, kids: impl Into<Vec<T>>) -> T {
    T(tag, vec![Name(name.into())], false, kids.into())
}

#[derive(Clone, Copy)]
enum Global {
    Def(u64),
    /// declaration and sort
    Data(u64, u64),
    /// declaration, place, fields, dimensions
    Con(u64, u64, usize, usize),
}

#[derive(Default)]
struct Reader<'a> {
    /// the next one last
    words: Vec<&'a str>,
    scope: Vec<&'a str>,
    levels: Vec<&'a str>,
    globals: HashMap<&'a str, Global>,
}

const ENDS: &[&str] = &[
    ")", "[", "]", "}", "⟩", "|", "↦", "=", "∧", "∨", "→", "×", "@", ";", "in", "where",
];

impl<'a> Reader<'a> {
    fn eat(&mut self, word: &str) -> bool {
        self.words.pop_if(|w| *w == word).is_some()
    }

    fn must(&mut self, word: &str) {
        assert!(self.eat(word), "{word} before {:?}", self.words.last());
    }

    fn next(&mut self) -> &'a str {
        self.words.pop().expect("a word")
    }

    fn under(&mut self, x: &'a str, read: impl FnOnce(&mut Self) -> T) -> T {
        self.scope.push(x);
        let t = read(self);
        self.scope.pop();
        t
    }

    /// x. t
    fn bound(&mut self, tag: u8, read: fn(&mut Self) -> T) -> T {
        let x = self.next();
        self.must(".");
        named(tag, x, [self.under(x, read)])
    }

    fn line(&mut self, read: fn(&mut Self) -> T) -> T {
        self.must("(");
        let t = self.bound(27, read);
        self.must(")");
        t
    }

    fn level(&mut self) -> Op {
        let bracket = self.eat("(");
        let l = self.next();
        let param = self.levels.iter().position(|x| *x == l).map(|p| p as u64);
        let n = if param.is_none() || self.eat("+") {
            let n = if param.is_some() { self.next() } else { l };
            n.parse().expect("a level")
        } else {
            0
        };
        assert!(!bracket || self.eat(")"));
        Level(n, param)
    }

    /// What names a constant, and its levels.
    fn constant(&mut self, tag: u8, ids: &[u64]) -> T {
        let mut levels = Vec::new();
        if self.words.iter().rev().nth(2) != Some(&":") && self.eat("{") {
            while !self.eat("}") {
                levels.push(self.level());
            }
        }
        let ids = ids.iter().copied().chain([levels.len() as u64]).map(Number);
        T(tag, ids.chain(levels).collect(), false, vec![])
    }

    fn cof(&mut self) -> T {
        let mut any = self.both();
        while self.eat("∨") {
            any = plain(22, [any, self.both()]);
        }
        any
    }

    fn both(&mut self) -> T {
        let one = |r: &mut Self| {
            if r.eat("(") {
                let c = r.cof();
                r.must(")");
                return c;
            }
            let a = r.atom();
            if r.eat("=") {
                plain(20, [a, r.atom()])
            } else {
                a
            }
        };
        let mut all = one(self);
        while self.eat("∧") {
            all = plain(21, [all, one(self)]);
        }
        all
    }

    /// [φ ↦ … | …], flat
    fn system(&mut self, parts: &[fn(&mut Self) -> T]) -> Vec<T> {
        let mut all = Vec::new();
        self.must("[");
        while !self.eat("]") {
            all.push(self.cof());
            self.must("↦");
            all.extend(parts.iter().map(|part| part(self)));
            self.eat("|");
        }
        all
    }

    /// (x y : A), if that comes: each name with the words of its type.
    fn binders(&mut self) -> Option<Vec<(&'a str, Vec<&'a str>)>> {
        let ahead = self.words.iter().rev().skip(1);
        let names = ahead
            .take_while(|w| !["(", ")", ":", "."].contains(w))
            .count();
        let colon = self.words.len().checked_sub(names + 2)?;
        (self.words.last() == Some(&"(") && self.words[colon] == ":").then(|| {
            let names = self.words.split_off(colon + 1);
            self.must(":");
            let (mut depth, mut at) = (1, self.words.len());
            while depth > 0 {
                at -= 1;
                depth += i32::from(self.words[at] == "(") - i32::from(self.words[at] == ")");
            }
            let ty = self.words.split_off(at);
            let names = names[..names.len() - 1].iter().rev();
            names.map(|x| (*x, ty.clone())).collect()
        })
    }

    /// The term in these words, which end with a bracket.
    fn within(&mut self, words: &[&'a str]) -> T {
        self.words.extend(words);
        let t = self.term();
        self.must(")");
        t
    }

    fn former(&mut self, x: &'a str, a: T) -> T {
        if self.eat("×") {
            let fields = [a, self.under(x, Self::term)];
            return T(8, vec![], true, fields.into());
        }
        self.eat("→");
        named(5, x, [a, self.under(x, Self::term)])
    }

    fn term(&mut self) -> T {
        if self.eat("λ") {
            if self.eat("[") {
                let c = self.cof();
                self.must("]");
                self.must(".");
                return plain(30, [c, self.under("", Self::term)]);
            }
            let mut binders = Vec::new();
            while !self.eat(".") {
                match self.binders() {
                    Some(all) => {
                        binders.extend(all.iter().map(|(x, ty)| (*x, 28 + u8::from(ty[1] == "𝔽"))))
                    }
                    None => binders.push((self.next(), 6)),
                }
            }
            self.scope.extend(binders.iter().map(|b| b.0));
            let body = self.term();
            self.scope.truncate(self.scope.len() - binders.len());
            return (binders.iter().rev()).fold(body, |t, (x, tag)| named(*tag, x, [t]));
        }
        if self.eat("let") {
            let x = self.next();
            self.must(":");
            let a = self.term();
            self.must("=");
            let t = self.term();
            self.must("in");
            return named(2, x, [a, t, self.under(x, Self::term)]);
        }
        if self.eat("⟨") {
            let x = self.next();
            self.must("⟩");
            return named(33, x, [self.under(x, Self::term)]);
        }
        if let Some(mut all) = self.binders() {
            let (x, ty) = all.pop().expect("a name");
            let doms = Vec::from_iter(all.iter().map(|(y, ty)| {
                let dom = self.within(ty);
                self.scope.push(y);
                dom
            }));
            let last = self.within(&ty);
            let end = self.former(x, last);
            self.scope.truncate(self.scope.len() - all.len());
            let doms = all.iter().zip(doms).rev();
            return doms.fold(end, |b, ((y, _), a)| named(5, y, [a, b]));
        }
        if self.words.last() == Some(&"[") {
            let close = self.words.iter().rposition(|w| ["]", "↦"].contains(w));
            if self.words[close.expect("a bracket")] == "↦" {
                return run(38, self.system(&[Self::term]));
            }
            self.must("[");
            let c = self.cof();
            self.must("]");
            return self.former("", plain(25, [c]));
        }
        let mut t = self.application();
        if self.eat("@") {
            t = run(34, vec![t, self.atom()]);
        }
        match self.words.last() {
            Some(&("→" | "×")) => self.former("", t),
            _ => t,
        }
    }

    /// Of a record or its type, after the brace. (No type names an earlier field.)
    fn fields(&mut self, tag: u8, between: &str) -> T {
        let (mut all, below) = (run(tag, vec![]), self.scope.len());
        while !self.eat("}") {
            all.1.push(Name(self.next().into()));
            self.must(between);
            all.3.push(self.term());
            self.scope.extend((tag == 8).then_some(""));
            self.eat(";");
        }
        self.scope.truncate(below);
        all
    }

    fn atoms(&mut self, n: usize) -> Vec<T> {
        (0..n).map(|_| self.atom()).collect()
    }

    fn ext(&mut self, family: T, a: T, b: T) -> T {
        let end = |tag| plain(20, [T(0, vec![Number(0)], false, vec![]), plain(tag, [])]);
        let faces = run(38, vec![end(17), a, end(18), b]);
        named(31, "i", [plain(32, [family, faces])])
    }

    fn application(&mut self) -> T {
        let tube = |r: &mut Self| r.bound(27, Self::term);
        let word = self.next();
        let mut t = match word {
            "coe" | "fcoe" => {
                let (ends, line) = (self.atoms(2), self.line(Self::term));
                let kids = ends.into_iter().chain([line, self.atom()]);
                plain(39 + u8::from(word == "fcoe"), Vec::from_iter(kids))
            }
            "tcoe" => {
                let sort = |r: &mut Self| run(50, r.atoms(2));
                let (ends, line) = (self.atoms(2), self.line(sort));
                self.must("⟨");
                let index = self.term();
                self.must("⟩");
                run(
                    41,
                    ends.into_iter().chain([line, self.atom(), index]).collect(),
                )
            }
            "hcom" | "cap" | "box" => {
                let front = self.atoms(3);
                let (tag, faces) = match word {
                    "box" => (46, self.system(&[|r| r.line(Self::term), Self::atom])),
                    _ => (if word == "cap" { 47 } else { 42 }, self.system(&[tube])),
                };
                run(
                    tag,
                    front
                        .into_iter()
                        .chain([self.atom()])
                        .chain(faces)
                        .collect(),
                )
            }
            "V" => plain(43, self.atoms(4)),
            "vin" => run(44, self.atoms(6)),
            "vproj" => run(45, self.atoms(5)),
            "the" => plain(3, self.atoms(2)),
            "\\nat" => {
                let n: BigUint = self.next().parse().expect("a numeral");
                let bytes = if n == BigUint::ZERO {
                    vec![]
                } else {
                    n.to_bytes_le()
                };
                T(48, vec![Bytes("nat".into()), Bytes(bytes)], false, vec![])
            }
            "in_s" => plain(36, [self.atom()]),
            "Sub" => {
                let base = self.atom();
                plain(
                    35,
                    Vec::from_iter([base].into_iter().chain(self.system(&[Self::term]))),
                )
            }
            "Path" => {
                let [family, a, b] = [(); 3].map(|()| self.under("", Self::atom));
                self.ext(family, a, b)
            }
            "PathP" | "Ext" => {
                let family = self.line(Self::term).3.pop().expect("a family");
                if word == "Ext" {
                    let faces = run(38, self.system(&[]));
                    return named(31, "i", [plain(32, [family, faces])]);
                }
                let [a, b] = [(); 2].map(|()| self.under("", Self::atom));
                self.ext(family, a, b)
            }
            "Type" => T(4, vec![self.level()], false, vec![]),
            "record" => {
                self.must("{");
                self.fields(9, "=")
            }
            "elim" => match self.globals[self.words.pop().expect("a sort")] {
                Global::Data(d, sort) => self.constant(13, &[d, sort]),
                _ => panic!("a sort"),
            },
            _ => match self
