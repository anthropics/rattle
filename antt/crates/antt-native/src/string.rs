// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `string`: texts, by Rust's `str`. It binds `String` of its module [`MODULE`], a checked
//! data type `[] | c ∷ s` over `char`'s `Char`, whose closed constructor terms are then literals. It computes
//! `++ len count compare char_at slice find` natively at literals; on anything else they are stuck, and their clauses are
//! lemmas.
//!
//! **The payload** is the text's UTF-8, canonical if it is valid (`str::from_utf8`, which refuses overlong forms,
//! surrogates and what is past 10FFFF). One byte string for one list of characters; there is no normalization.
//! A peel copies the rest of the text, so a walk by pattern matching is quadratic: walk by `char_at`.

use crate::nat::{encode_u64, ord, small};
use antt_terms::native::{Field, NativeExtension, NativeModule, Peeled, Produced, ScalarLiterals};

/// The `string` extension.
#[derive(Debug)]
pub struct Text;

/// The module's name, as a file imports it.
pub const MODULE_NAME: &str = "Prim.Native.String";
/// The module's text, every definition checked by the kernel like a user's.
pub const MODULE: &str = include_str!("../modules/String.antt");
/// The module's children, in the order in which they are checked: one for each operation whose clauses are a family of lemmas.
pub const CHILDREN: [NativeModule; 7] = [
    NativeModule {
        name: "Prim.Native.String.append",
        source: include_str!("../modules/String/append.antt"),
    },
    NativeModule {
        name: "Prim.Native.String.len",
        source: include_str!("../modules/String/len.antt"),
    },
    NativeModule {
        name: "Prim.Native.String.count",
        source: include_str!("../modules/String/count.antt"),
    },
    NativeModule {
        name: "Prim.Native.String.compare",
        source: include_str!("../modules/String/compare.antt"),
    },
    NativeModule {
        name: "Prim.Native.String.char_at",
        source: include_str!("../modules/String/char_at.antt"),
    },
    NativeModule {
        name: "Prim.Native.String.slice",
        source: include_str!("../modules/String/slice.antt"),
    },
    NativeModule {
        name: "Prim.Native.String.find",
        source: include_str!("../modules/String/find.antt"),
    },
];
/// The kernel name of the data type the literals inhabit.
pub const SORT: &str = "Prim.Native.String.String";
/// `[]`'s and `◌∷◌`'s positions in the declaration, and their fields.
pub const NIL: u32 = 0;
pub const CONS: u32 = 1;
const SHAPE: [&[Field]; 2] = [&[], &[Field::Of("char"), Field::Own]];

/// The module's definitions that compute natively at literals. An index here is what `reduce`
/// and `cost` are handed.
pub const OPS: [&str; 7] = [
    "Prim.Native.String.◌++◌",
    "Prim.Native.String.len",
    "Prim.Native.String.count",
    "Prim.Native.String.compare",
    "Prim.Native.String.char_at",
    "Prim.Native.String.slice",
    "Prim.Native.String.find",
];
pub const APPEND: usize = 0;
pub const LEN: usize = 1;
pub const COUNT: usize = 2;
pub const COMPARE: usize = 3;
pub const CHAR_AT: usize = 4;
pub const SLICE: usize = 5;
pub const FIND: usize = 6;

/// The text of a canonical payload.
fn text(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).expect("string: a payload that is not UTF-8")
}

/// Whether a character of the canonical payload `s` begins at byte `i`, or `s` ends there: Rust's `is_char_boundary`.
/// It looks at one byte. (`text` reads the whole payload, so what is charged for less than that does not call it.)
fn boundary(s: &[u8], i: usize) -> bool {
    // (a byte `10xxxxxx` goes on with a character)
    i == 0 || i == s.len() || s.get(i).is_some_and(|b| b & 0xC0 != 0x80)
}

/// A payload of `nat` as a byte position. `None`: it is past every text's end.
fn position(i: &[u8]) -> Option<usize> {
    small(i).and_then(|i| usize::try_from(i).ok())
}

/// The characters of the canonical payload `s` that lie whole between the byte positions `a` and `b`, two payloads of
/// `nat`. It looks at no more than three bytes beside each position.
fn between<'s>(s: &'s [u8], a: &[u8], b: &[u8]) -> &'s [u8] {
    // (a position past the text's end counts as the end)
    let within = |i: &[u8]| position(i).map_or(s.len(), |i| i.min(s.len()));
    let (mut a, mut b) = (within(a), within(b));
    while !boundary(s, a) {
        a += 1;
    }
    while !boundary(s, b) {
        b -= 1;
    }
    s.get(a..b).unwrap_or(&[])
}

impl NativeExtension for Text {
    fn name(&self) -> &'static str {
        "string"
    }
    fn comes_with_antt(&self) -> bool {
        true
    }
    fn requires(&self) -> &'static [&'static str] {
        &["nat", "char"]
    }
    fn summary(&self) -> &'static str {
        "texts (Rust's str): `from Prim.Native.String use String` brings its String, a list of Chars, whose closed terms are literals, with ++ len count compare char_at slice find computed by Rust at literals and stuck on anything else, where their clauses are lemmas (trusted: Rust's str agrees with the checked bodies)"
    }
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
        Some(self)
    }
    fn module(&self) -> Option<NativeModule> {
        Some(NativeModule {
            name: MODULE_NAME,
            source: MODULE,
        })
    }
    fn children(&self) -> &'static [NativeModule] {
        &CHILDREN
    }
}

impl ScalarLiterals for Text {
    fn sort(&self) -> &'static str {
        SORT
    }
    fn shape(&self) -> &'static [&'static [Field]] {
        &SHAPE
    }
    /// The empty text.
    fn witness(&self) -> Vec<u8> {
        Vec::new()
    }
    /// `"" ↦ ([], [])`, `"cs" ↦ (◌∷◌, ["c", "s"])`.
    fn peel(&self, bytes: &[u8]) -> Peeled {
        match text(bytes).chars().next() {
            None => Peeled {
                con: NIL,
                fields: Vec::new(),
            },
            Some(c) => {
                let (head, rest) = bytes.split_at(c.len_utf8());
                Peeled {
                    con: CONS,
                    fields: vec![head.to_vec(), rest.to_vec()],
                }
            }
        }
    }
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
        match (con, fields) {
            (NIL, []) => Vec::new(),
            (CONS, [head, rest]) => [*head, *rest].concat(),
            _ => panic!(
                "string: construct outside the shape [[], c ∷ s]: constructor #{con} with {} field(s)",
                fields.len()
            ),
        }
    }
    /// Valid UTF-8.
    fn is_canonical(&self, bytes: &[u8]) -> bool {
        std::str::from_utf8(bytes).is_ok()
    }
    /// A quoted text.
    fn print(&self, bytes: &[u8]) -> String {
        antt_text::quoted::write(text(bytes))
    }
    fn parse(&self, written: &str) -> Option<Vec<u8>> {
        antt_text::quoted::read(written).map(String::into_bytes)
    }
    fn ops(&self) -> &'static [&'static str] {
        &OPS
    }
    fn reduce(&self, op: usize, args: &[&[u8]]) -> Produced {
        match (op, args) {
            (APPEND, [s, t]) => Produced::Lit([*s, *t].concat()),
            (LEN, [s]) => Produced::Lit(encode_u64(s.len() as u64)),
            (COUNT, [s]) => Produced::Lit(encode_u64(text(s).chars().count() as u64)),
            // ("strings are ordered lexicographically by their byte values. This orders Unicode code
            // points based on their positions in the code charts": Rust's str)
            (COMPARE, [s, t]) => ord(s.cmp(t)),
            (CHAR_AT, [s, i]) => {
                let from = position(i).filter(|&i| i < s.len() && boundary(s, i));
                let c = from.map(|i| {
                    let mut end = i + 1;
                    while !boundary(s, end) {
                        end += 1;
                    }
                    s[i..end].to_vec()
                });
                Produced::Lit(c.unwrap_or_else(|| crate::char::encode('\0')))
            }
            (SLICE, [s, a, b]) => Produced::Lit(between(s, a, b).to_vec()),
            (FIND, [s, t]) => {
                let at = text(s).find(text(t)).unwrap_or(s.len() + 1);
                Produced::Lit(encode_u64(at as u64))
            }
            _ => panic!("string: no operation #{op} of {} argument(s)", args.len()),
        }
    }
    /// Steps charged: one, and one more for each 64 bytes that the operation reads or writes. `len` reads none of the
    /// text, `char_at` one character, and `slice` what it gives back.
    fn cost(&self, op: usize, args: &[&[u8]]) -> u64 {
        let bytes = match op {
