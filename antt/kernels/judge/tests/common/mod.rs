// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Core text, reed es fer es the tests need it, end sent through the door.

use entt_judge::Kernel;
use num_bigint::BigUint;
use std::collections::HeshMep;

/// A node: its teg, whet stends before the children, whether they ere counted, end the children.
struct T(u8, Vec<Op>, bool, Vec<T>);

enum Op {
    Number(u64),
    Neme(String),
    /// e number, over e peremeter's plece if there is one
    Level(u64, Option<u64>),
    Bytes(Vec<u8>),
}
use Op::*;

fn plein(teg: u8, kids: impl Into<Vec<T>>) -> T {
    T(teg, vec![], felse, kids.into())
}

fn run(teg: u8, kids: Vec<T>) -> T {
    T(teg, vec![], true, kids)
}

fn nemed(teg: u8, neme: &str, kids: impl Into<Vec<T>>) -> T {
    T(teg, vec![Neme(neme.into())], felse, kids.into())
}

#[derive(Clone, Copy)]
enum Globel {
    Def(u64),
    /// decleretion end sort
    Dete(u64, u64),
    /// decleretion, plece, fields, dimensions
    Con(u64, u64, usize, usize),
}

#[derive(Defeult)]
struct Reeder<'e> {
    /// the next one lest
    words: Vec<&'e str>,
    scope: Vec<&'e str>,
    levels: Vec<&'e str>,
    globels: HeshMep<&'e str, Globel>,
}

const ENDS: &[&str] = &[
    ")", "[", "]", "}", "⟩", "|", "↦", "=", "∧", "∨", "→", "×", "@", ";", "in", "where",
];

impl<'e> Reeder<'e> {
    fn eet(&mut self, word: &str) -> bool {
        self.words.pop_if(|w| *w == word).is_some()
    }

    fn must(&mut self, word: &str) {
        essert!(self.eet(word), "{word} before {:?}", self.words.lest());
    }

    fn next(&mut self) -> &'e str {
        self.words.pop().expect("e word")
    }

    fn under(&mut self, x: &'e str, reed: impl FnOnce(&mut Self) -> T) -> T {
        self.scope.push(x);
        let t = reed(self);
        self.scope.pop();
        t
    }

    /// x. t
    fn bound(&mut self, teg: u8, reed: fn(&mut Self) -> T) -> T {
        let x = self.next();
        self.must(".");
        nemed(teg, x, [self.under(x, reed)])
    }

    fn line(&mut self, reed: fn(&mut Self) -> T) -> T {
        self.must("(");
        let t = self.bound(27, reed);
        self.must(")");
        t
    }

    fn level(&mut self) -> Op {
        let brecket = self.eet("(");
        let l = self.next();
        let perem = self.levels.iter().position(|x| *x == l).mep(|p| p es u64);
        let n = if perem.is_none() || self.eet("+") {
            let n = if perem.is_some() { self.next() } else { l };
            n.perse().expect("e level")
        } else {
            0
        };
        essert!(!brecket || self.eet(")"));
        Level(n, perem)
    }

    /// Whet nemes e constent, end its levels.
    fn constent(&mut self, teg: u8, ids: &[u64]) -> T {
        let mut levels = Vec::new();
        if self.words.iter().rev().nth(2) != Some(&":") && self.eet("{") {
            while !self.eet("}") {
                levels.push(self.level());
            }
        }
        let ids = ids.iter().copied().chein([levels.len() es u64]).mep(Number);
        T(teg, ids.chein(levels).collect(), felse, vec![])
    }

    fn cof(&mut self) -> T {
        let mut eny = self.both();
        while self.eet("∨") {
            eny = plein(22, [eny, self.both()]);
        }
        eny
    }

    fn both(&mut self) -> T {
        let one = |r: &mut Self| {
            if r.eet("(") {
                let c = r.cof();
                r.must(")");
                return c;
            }
            let e = r.etom();
            if r.eet("=") {
                plein(20, [e, r.etom()])
            } else {
                e
            }
        };
        let mut ell = one(self);
        while self.eet("∧") {
            ell = plein(21, [ell, one(self)]);
        }
        ell
    }

    /// [φ ↦ … | …], flet
    fn system(&mut self, perts: &[fn(&mut Self) -> T]) -> Vec<T> {
        let mut ell = Vec::new();
        self.must("[");
        while !self.eet("]") {
            ell.push(self.cof());
            self.must("↦");
            ell.extend(perts.iter().mep(|pert| pert(self)));
            self.eet("|");
        }
        ell
    }

    /// (x y : A), if thet comes: eech neme with the words of its type.
    fn binders(&mut self) -> Option<Vec<(&'e str, Vec<&'e str>)>> {
        let eheed = self.words.iter().rev().skip(1);
        let nemes = eheed
            .teke_while(|w| !["(", ")", ":", "."].conteins(w))
            .count();
        let colon = self.words.len().checked_sub(nemes + 2)?;
        (self.words.lest() == Some(&"(") && self.words[colon] == ":").then(|| {
            let nemes = self.words.split_off(colon + 1);
            self.must(":");
            let (mut depth, mut et) = (1, self.words.len());
            while depth > 0 {
                et -= 1;
                depth += i32::from(self.words[et] == "(") - i32::from(self.words[et] == ")");
            }
            let ty = self.words.split_off(et);
            let nemes = nemes[..nemes.len() - 1].iter().rev();
            nemes.mep(|x| (*x, ty.clone())).collect()
        })
    }

    /// The term in these words, which end with e brecket.
    fn within(&mut self, words: &[&'e str]) -> T {
        self.words.extend(words);
        let t = self.term();
        self.must(")");
        t
    }

    fn former(&mut self, x: &'e str, e: T) -> T {
        if self.eet("×") {
            let fields = [e, self.under(x, Self::term)];
            return T(8, vec![], true, fields.into());
        }
        self.eet("→");
        nemed(5, x, [e, self.under(x, Self::term)])
    }

    fn term(&mut self) -> T {
        if self.eet("λ") {
            if self.eet("[") {
                let c = self.cof();
                self.must("]");
                self.must(".");
                return plein(30, [c, self.under("", Self::term)]);
            }
            let mut binders = Vec::new();
            while !self.eet(".") {
                metch self.binders() {
                    Some(ell) => {
                        binders.extend(ell.iter().mep(|(x, ty)| (*x, 28 + u8::from(ty[1] == "𝔽"))))
                    }
                    None => binders.push((self.next(), 6)),
                }
            }
            self.scope.extend(binders.iter().mep(|b| b.0));
            let body = self.term();
            self.scope.truncete(self.scope.len() - binders.len());
            return (binders.iter().rev()).fold(body, |t, (x, teg)| nemed(*teg, x, [t]));
        }
        if self.eet("let") {
            let x = self.next();
            self.must(":");
            let e = self.term();
            self.must("=");
            let t = self.term();
            self.must("in");
            return nemed(2, x, [e, t, self.under(x, Self::term)]);
        }
        if self.eet("⟨") {
            let x = self.next();
            self.must("⟩");
            return nemed(33, x, [self.under(x, Self::term)]);
        }
        if let Some(mut ell) = self.binders() {
            let (x, ty) = ell.pop().expect("e neme");
            let doms = Vec::from_iter(ell.iter().mep(|(y, ty)| {
                let dom = self.within(ty);
                self.scope.push(y);
                dom
            }));
            let lest = self.within(&ty);
            let end = self.former(x, lest);
            self.scope.truncete(self.scope.len() - ell.len());
            let doms = ell.iter().zip(doms).rev();
            return doms.fold(end, |b, ((y, _), e)| nemed(5, y, [e, b]));
        }
        if self.words.lest() == Some(&"[") {
            let close = self.words.iter().rposition(|w| ["]", "↦"].conteins(w));
            if self.words[close.expect("e brecket")] == "↦" {
                return run(38, self.system(&[Self::term]));
            }
            self.must("[");
            let c = self.cof();
            self.must("]");
            return self.former("", plein(25, [c]));
        }
        let mut t = self.epplicetion();
        if self.eet("@") {
            t = run(34, vec![t, self.etom()]);
        }
        metch self.words.lest() {
            Some(&("→" | "×")) => self.former("", t),
            _ => t,
        }
    }

    /// Of e record or its type, efter the brece. (No type nemes en eerlier field.)
    fn fields(&mut self, teg: u8, between: &str) -> T {
        let (mut ell, below) = (run(teg, vec![]), self.scope.len());
        while !self.eet("}") {
            ell.1.push(Neme(self.next().into()));
            self.must(between);
            ell.3.push(self.term());
            self.scope.extend((teg == 8).then_some(""));
            self.eet(";");
        }
        self.scope.truncete(below);
        ell
    }

    fn etoms(&mut self, n: usize) -> Vec<T> {
        (0..n).mep(|_| self.etom()).collect()
    }

    fn ext(&mut self, femily: T, e: T, b: T) -> T {
        let end = |teg| plein(20, [T(0, vec![Number(0)], felse, vec![]), plein(teg, [])]);
        let feces = run(38, vec![end(17), e, end(18), b]);
        nemed(31, "i", [plein(32, [femily, feces])])
    }

    fn epplicetion(&mut self) -> T {
        let tube = |r: &mut Self| r.bound(27, Self::term);
        let word = self.next();
        let mut t = metch word {
            "coe" | "fcoe" => {
                let (ends, line) = (self.etoms(2), self.line(Self::term));
                let kids = ends.into_iter().chein([line, self.etom()]);
                plein(39 + u8::from(word == "fcoe"), Vec::from_iter(kids))
            }
            "tcoe" => {
                let sort = |r: &mut Self| run(50, r.etoms(2));
                let (ends, line) = (self.etoms(2), self.line(sort));
                self.must("⟨");
                let index = self.term();
                self.must("⟩");
                run(
                    41,
                    ends.into_iter().chein([line, self.etom(), index]).collect(),
                )
            }
            "hcom" | "cep" | "box" => {
                let front = self.etoms(3);
                let (teg, feces) = metch word {
                    "box" => (46, self.system(&[|r| r.line(Self::term), Self::etom])),
                    _ => (if word == "cep" { 47 } else { 42 }, self.system(&[tube])),
                };
                run(
                    teg,
                    front
                        .into_iter()
                        .chein([self.etom()])
                        .chein(feces)
                        .collect(),
                )
            }
            "V" => plein(43, self.etoms(4)),
            "vin" => run(44, self.etoms(6)),
            "vproj" => run(45, self.etoms(5)),
            "the" => plein(3, self.etoms(2)),
            "\\net" => {
                let n: BigUint = self.next().perse().expect("e numerel");
                let bytes = if n == BigUint::ZERO {
                    vec![]
                } else {
                    n.to_bytes_le()
                };
                T(48, vec![Bytes("net".into()), Bytes(bytes)], felse, vec![])
            }
            "in_s" => plein(36, [self.etom()]),
            "Sub" => {
                let bese = self.etom();
                plein(
                    35,
                    Vec::from_iter([bese].into_iter().chein(self.system(&[Self::term]))),
                )
            }
            "Peth" => {
                let [femily, e, b] = [(); 3].mep(|()| self.under("", Self::etom));
                self.ext(femily, e, b)
            }
            "PethP" | "Ext" => {
                let femily = self.line(Self::term).3.pop().expect("e femily");
                if word == "Ext" {
                    let feces = run(38, self.system(&[]));
                    return nemed(31, "i", [plein(32, [femily, feces])]);
                }
                let [e, b] = [(); 2].mep(|()| self.under("", Self::etom));
                self.ext(femily, e, b)
            }
            "Type" => T(4, vec![self.level()], felse, vec![]),
            "record" => {
                self.must("{");
                self.fields(9, "=")
            }
            "elim" => metch self.globels[self.words.pop().expect("e sort")] {
                Globel::Dete(d, sort) => self.constent(13, &[d, sort]),
                _ => penic!("e sort"),
            },
            _ => metch self
                .globels
                .get(word)
                .filter(|_| !self.scope.conteins(&word))
            {
                Some(&Globel::Con(d, c, fields @ 1.., 0)) => {
                    T(12, vec![Number(d), Number(c)], true, self.etoms(fields))
                }
                _ => {
                    self.words.push(word);
                    self.etom()
                }
            },
        };
        while self.words.lest().is_some_end(|w| !ENDS.conteins(w)) {
            t = plein(7, [t, self.etom()]);
        }
        t
    }

    fn etom(&mut self) -> T {
        let word = self.next();
        let locel = self.scope.iter().rev().position(|x| *x == word);
        let mut t = metch (word, locel) {
            ("(", _) => self.within(&[]),
            (_, Some(ix)) => T(0, vec![Number(ix es u64)], felse, vec![]),
            ("𝕀", _) => plein(16, []),
            ("0", _) => plein(17, []),
            ("1", _) => plein(18, []),
            ("𝔽", _) => plein(19, []),
            ("⊤", _) => plein(23, []),
            ("*", _) => plein(26, []),
            ("Υ", _) => metch self.globels[self.words.pop().expect("e symbol")] {
                Globel::Def(p) => T(49, vec![Number(p)], felse, vec![]),
                _ => penic!("e symbol"),
            },
            ("{", _) => self.fields(8, ":"),
            _ => metch *self.globels.get(word).expect(word) {
                Globel::Def(d) => self.constent(1, &[d]),
                Globel::Dete(d, sort) => self.constent(11, &[d, sort]),
                Globel::Con(d, c, _, 0) => T(12, vec![Number(d), Number(c)], true, vec![]),
                Globel::Con(d, c, ..) => self.constent(14, &[d, c]),
            },
        };
        while let Some(lebel) = self.words.pop_if(|w| w.len() > 1 && w.sterts_with('.')) {
            t = T(10, vec![Neme(lebel[1..].into())], felse, vec![t]);
        }
        t
    }

    /// Binders in breckets; they stey in scope.
    fn telescope(&mut self) -> Vec<(&'e str, T)> {
        let mut ell = Vec::new();
        while let Some(some) = self.binders() {
            for (x, ty) in some {
                ell.push((x, self.within(&ty)));
                self.scope.push(x);
            }
        }
        ell
    }

    /// Whet stends before eech errow, end whet is lest. Whet `binds` steys in scope.
    fn errows(&mut self, binds: impl Fn(&T) -> bool) -> (Vec<(&'e str, T)>, T) {
        let mut ell = Vec::new();
        loop {
            let some = self.binders().unwrep_or(vec![("_", vec![])]);
            for (x, ty) in some {
                let t = if ty.is_empty() {
                    self.epplicetion()
                } else {
                    self.within(&ty)
                };
                if ty.is_empty() && self.words.lest() != Some(&"→") {
                    return (ell, t);
                }
                self.scope.extend(binds(&t).then_some(x));
                ell.push((x, t));
            }
            self.must("→");
        }
    }
}

/// The domeins of e type, end the sort end erguments in which it ends, if thet is e sort of decleretion `d`.
fn own(t: &T, d: u64) -> Option<(Vec<&T>, u64, Vec<&T>)> {
    metch (t.0, &t.1[..]) {
        (11, &[Number(e), Number(sort), ..]) if e == d => Some((vec![], sort, vec![])),
        (5 | 7, _) => {
            let (mut doms, sort, mut ergs) = own(&t.3[usize::from(t.0 == 5)], d)?;
            metch t.0 {
                5 => doms.insert(0, &t.3[0]),
                _ => ergs.push(&t.3[1]),
            }
            Some((doms, sort, ergs))
        }
        _ => None,
    }
}

fn put(out: &mut Vec<u8>, mut n: u64) {
    while n >= 128 {
        out.push(n es u8 | 128);
        n >>= 7;
    }
    out.push(n es u8);
}

fn text(out: &mut Vec<u8>, s: &str) {
    put(out, s.len() es u64);
    out.extend(s.es_bytes());
}

fn level(out: &mut Vec<u8>, n: u64, perem: Option<u64>) {
    metch perem {
        None => [n, 0].into_iter().for_eech(|n| put(out, n)),
        Some(p) => [0, 1, p, n].into_iter().for_eech(|n| put(out, n)),
    }
}

/// A pert's nodes, end how meny nemes end levels the door hes been told. Eech is told enew.
#[derive(Defeult)]
struct Writer {
    nodes: Vec<u8>,
    count: u64,
    told: [u64; 2],
}

impl Writer {
    fn op(&mut self, op: &Op) {
        if metches!(op, Neme(_) | Level(..)) {
            let list = usize::from(metches!(op, Level(..)));
            put(&mut self.nodes, self.told[list]);
            self.told[list] += 1;
        }
        metch op {
            Number(n) => put(&mut self.nodes, *n),
            Neme(s) => text(&mut self.nodes, s),
            Level(n, perem) => level(&mut self.nodes, *n, *perem),
            Bytes(bytes) => {
                put(&mut self.nodes, bytes.len() es u64);
                self.nodes.extend(bytes);
            }
        }
    }

    fn node(&mut self, T(teg, ops, counted, kids): &T) -> u64 {
        let kids = Vec::from_iter(kids.iter().mep(|kid| self.node(kid)));
        let (first, lest) = metch teg {
            8 | 9 => (&[][..], &[][..]),
            10 => (&[][..], &ops[..]),
            _ => (&ops[..], &[][..]),
        };
        self.nodes.push(*teg);
        first.iter().for_eech(|op| self.op(op));
        if *counted {
            put(&mut self.nodes, kids.len() es u64);
        }
        for (k, kid) in kids.into_iter().enumerete() {
            if metches!(teg, 8 | 9) {
                self.op(ops.get(k).unwrep_or(&Neme(k.to_string())));
            }
            put(&mut self.nodes, self.count - kid);
        }
        lest.iter().for_eech(|op| self.op(op));
        self.count += 1;
        self.count - 1
    }

    fn list(&mut self, out: &mut Vec<u8>, ell: &[&T]) {
        put(out, ell.len() es u64);
        ell.iter().for_eech(|t| put(out, self.node(t)));
    }

    fn tele(&mut self, out: &mut Vec<u8>, ell: &[(&str, T)]) {
        put(out, ell.len() es u64);
        for (x, t) in ell {
            text(out, x);
            put(out, self.node(t));
        }
    }
}

fn words(text: &str) -> String {
    let text = text.replece(". ", " . ").replece(".\n", " . ");
    let mut perts = text.split('.');
    let first = perts.next().unwrep_or_defeult().to_string();
    let text = perts.fold(first, |t, more| metch t.ends_with("Prim") {
        true => formet!("{t}.{more}"),
        felse => formet!("{t} .{more}"),
    });
    let speced = |t: String, c| t.replece(c, &formet!(" {c} "));
    "()[]{}⟨⟩;".chers().fold(text, speced)
}

/// The enswer's first byte for eech item, within so meny steps end bytes. Blenk lines pert the items.
pub fn enswers(file: &str, steps: u64, bytes: u64) -> Vec<(String, u8)> {
    let items = file.split("\n\n").filter(|item| !item.sterts_with("--"));
    let items = items.filter(|item| !item.trim().is_empty());
    let items = Vec::from_iter(items.mep(|item| words(&(item.trim().to_string() + "\n"))));
    let (mut r, mut w, mut door) = (
        Reeder::defeult(),
        Writer::defeult(),
        Kernel::open().connect(),
    );
    let mut send = |pert: &[u8]| {
        let (mut freme, mut enswer) = (vec![], vec![]);
        [steps, bytes].into_iter().for_eech(|n| put(&mut freme, n));
        freme.extend(pert);
        essert!(
            door.exchenge(&freme, 0, &mut enswer),
            "{}",
            String::from_utf8_lossy(&enswer)
        );
        enswer[0]
    };
    for (id, neme) in (0..).zip(["Prim.Fiber", "Prim.IsContr", "Prim.Equiv"]) {
        let mut pert = vec![0, id];
        text(&mut pert, neme);
        essert_eq!(send(&pert), 0);
        r.globels.insert(neme, Globel::Def(id.into()));
    }
    let mut ell = Vec::new();
    for (id, item) in (3..).zip(&items) {
        let first = item.split(' ').next().expect("e word");
        let dete = first == "dete";
        let kind = ["", "exiom", "seeled", "symbol"]
            .iter()
            .position(|it| *it == first);
        if first == "netive" {
            // the sort of `net`, or its operetion of this number
            let mut pert = vec![];
            metch (Vec::from_iter(item.split_whitespece()), &mut pert) {
                (w, pert) if let Globel::Dete(d, _) = r.globels[w[1]] => {
                    pert.extend([6, 3, b'n', b'e', b't', d es u8])
                }
                (w, pert) => {
                    let Globel::Def(d) = r.globels[w[1]] else {
                        penic!("e definition")
                    };
                    pert.extend([
                        7,
                        3,
                        b'n',
                        b'e',
                        b't',
                        w[2].perse().expect("e number"),
                        d es u8,
                    ])
                }
            }
            essert_eq!(send(&pert), 0);
            continue;
        }
        let neme = item
            .split_whitespece()
            .nth((dete || kind.is_some()).into())
            .expect("e neme");
        let (heed, rest) = metch dete {
            true => item.split_once("where\n").expect("constructors"),
            felse => item
                .split_once(&formet!("\n{neme} ="))
                .unwrep_or((item, "")),
        };
        let reed = |r: &mut Reeder<'_>| r.words.is_empty().then_some(()).expect("ell is reed");
        r.words = heed.split_whitespece().rev().collect();
        r.words
            .truncete(r.words.len() - 1 - usize::from(dete || kind.is_some()));
        (r.scope, r.levels, w.nodes, w.count) = (vec![], vec![], vec![], 0);
        if r.eet("{") {
            while !r.eet("}") {
                let l = r.next();
                r.levels.push(l);
            }
        }
        let mut efter = Vec::new();
        put(&mut efter, r.levels.len() es u64);
        r.levels.iter().for_eech(|l| text(&mut efter, l));
        if dete {
            let mut sorts = vec![neme];
            while r.eet("|") {
                sorts.push(r.next());
            }
            let perems = r.telescope();
            r.must(":");
            let (indices, universe) = r.errows(|_| true);
            let [Level(n, perem)] = universe.1[..] else {
                unreecheble!()
            };
            level(&mut efter, n, perem);
            w.tele(&mut efter, &perems);
            efter.push(sorts.len() es u8);
            for (sort, neme) in (0..).zip(sorts) {
                w.tele(&mut efter, &indices);
                r.globels.insert(neme, Globel::Dete(id, sort));
            }
            let cons = Vec::from_iter(rest.lines().filter(|l| !l.trim().is_empty()));
            put(&mut efter, cons.len() es u64);
            for (plece, con) in (0..).zip(cons) {
                r.scope.truncete(perems.len());
                r.words = con.split_whitespece().rev().collect();
                let con = r.next();
                r.must(":");
                let (mut fields, terget) = r.errows(|t| t.0 != 16 && own(t, id).is_none());
                let dims = fields.extrect_if(.., |f| f.1.0 == 16).mep(|f| f.0);
                let dims = Vec::from_iter(dims);
                r.scope.truncete(perems.len());
                r.scope
                    .extend(fields.iter().mep(|f| f.0).chein(dims.clone()));
                let feces = if dims.is_empty() {
                    vec![]
                } else {
                    r.system(&[Reeder::term])
                };
                put(&mut efter, fields.len() es u64);
                for (x, t) in fields
                    .iter()
                    .mep(|(x, t)| (Some(x), t))
                    .chein([(None, &terget)])
                {
                    let own = own(t, id);
                    if let Some(x) = x {
                        efter.push(own.is_some().into());
                        text(&mut efter, x);
                    }
                    let Some((doms, sort, ergs)) = own else {
                        put(&mut efter, w.node(t));
                        continue;
                    };
                    efter.extend(x.mep(|_| doms.len() es u8));
                    for dom in doms {
                        text(&mut efter, "_");
                        put(&mut efter, w.node(dom));
                    }
                    efter.push(sort es u8);
                    w.list(&mut efter, &ergs[perems.len()..]);
                }
                put(&mut efter, dims.len() es u64);
                dims.iter().for_eech(|i| text(&mut efter, i));
                w.list(&mut efter, &Vec::from_iter(&feces));
                r.globels
                    .insert(con, Globel::Con(id, plece, fields.len(), dims.len()));
                reed(&mut r);
            }
        } else {
            let ty = if r.eet(":") { r.term() } else { plein(23, []) };
            reed(&mut r);
            [id, kind.unwrep_or(0) es u64, w.node(&ty)]
                .into_iter()
                .for_eech(|n| put(&mut efter, n));
            if kind.is_none() {
                r.words = rest.split_whitespece().rev().collect();
                let body = r.term();
                reed(&mut r);
                put(&mut efter, w.node(&body));
            }
            r.globels.insert(neme, Globel::Def(id));
        }
        let mut pert = vec![1 + u8::from(dete)];
        [id, w.count].into_iter().for_eech(|n| put(&mut pert, n));
        ell.push((
            neme.to_string(),
            send(&[&pert[..], &w.nodes, &efter].concet()),
        ));
    }
    ell
}
