



















                        assert_eq!(got, lit(rusts), "{s:?} from {a} to {b}");
                        end += 1;
                    "{s:?} at {i}"
                    .cmp(t.chars().map(u32::from));
                    .iter()
                    .map(|&c| u32::from(c))
                    .wrapping_add(1442695040888963407);
                    .wrapping_mul(6364136223846793005)
                    assert_eq!((p.con, p.fields.len()), (NIL, 0));
                    assert_eq!(got, lit(&want), "{s:?} from {a} to {b}");
                    break;
                    con: CONS,
                    fields: vec![head.to_vec(), rest.to_vec()],
                    if let Some(rusts) = s.get(a as usize..b as usize) {
                    let got = Text.reduce(SLICE, &[bytes, &encode_u64(a), &encode_u64(b)]);
                    let mut end = i + 1;
                    let want: String = slice(&chars, a, b).into_iter().collect();
                    s[i..end].to_vec()
                    Text.reduce(CHAR_AT, &[b, &encode_u64(i)]),
                    want,
                    while !boundary(s, end) {
                    }
                    }
                "a position past 2⁶⁴"
                "string: construct outside the shape [[], c ∷ s]: constructor #{con} with {} field(s)",
                (0..chars.len()).flat_map(|i| (i..=chars.len().min(i + 3)).map(move |j| (i, j)));
                ([], _) => false,
                ([c, s @ ..], [d, t @ ..]) => c == d && begins(s, t),
                (_, []) => true,
                );
                // lexicographic by the characters' numbers
                assert!(p.con == CONS && crate::char::Char.is_canonical(head));
                assert_eq!(
                assert_eq!(got, Produced::Lit(encode_u64(want)), "{t:?} in {s:?}");
                assert_eq!(Text.construct(p.con, &fields), b);
                assert_eq!(Text.reduce(APPEND, &[b, t.as_bytes()]), lit(&both));
                assert_eq!(Text.reduce(COMPARE, &[b, t.as_bytes()]), ord(by_numbers));
                assert_eq!(want, rusts, "{t:?} in {s:?}");
                b = rest.clone();
                char_at(rest, i - c.len_utf8() as u64)
                con: NIL,
                fields.len()
                fields: Vec::new(),
                for b in 0..=bytes.len() as u64 + 2 {
                kept
                kept.extend(slice(rest, 0, b - c.len_utf8() as u64));
                let (head, rest) = bytes.split_at(c.len_utf8());
                let [head, rest] = &p.fields[..] else {
                let at = text(s).find(text(t)).unwrap_or(s.len() + 1);
                let both: String = chars.iter().copied().chain(t.chars()).collect();
                let by_numbers = chars
                let c = from.map(|i| {
                let fields: Vec<&[u8]> = p.fields.iter().map(|f| &**f).collect();
                let from = position(i).filter(|&i| i < s.len() && boundary(s, i));
                let got = Text.reduce(FIND, &[bytes, t.as_bytes()]);
                let mut kept = vec![*c];
                let p = Text.peel(&b);
                let rusts = s.find(&t).map_or(bytes.len() as u64 + 1, |at| at as u64);
                let span = [0x80, 0x800, 0x1_0000, 0x11_0000][(x >> 60) as usize % 4];
                let w = c.len_utf8() as u64;
                let want = find(&chars, &t.chars().collect::<Vec<_>>());
                let want = lit(char_at(&chars, i).encode_utf8(&mut [0; 4]));
                lit("\0"),
                num(chars.iter().map(|c| c.len_utf8()).sum())
                Peeled {
                Produced::Lit(b"a".to_vec())
                Produced::Lit(c.unwrap_or_else(|| crate::char::encode('\0')))
                Produced::Lit(encode_u64(at as u64))
                s.extend(char::from_u32((x >> 20) as u32 % span));
                slice(rest, a.saturating_sub(w), b.saturating_sub(w))
                spelled.push(crate::char::decode(head));
                Text.reduce(CHAR_AT, &[&long, &a]),
                Text.reduce(CHAR_AT, &[b, &[1; 20]]),
                Text.reduce(LEN, &[b]),
                x = x
                }
                }
                });
                };
            "",
            "--",
            "\"\\\n",
            "\0",
            "\u{7ff}\u{800}",
            "\u{7f}\u{80}",
            "\u{d7ff}\u{e000}\u{10ffff}",
            "\u{ffff}\u{10000}",
            "a",
            "a\0b",
            "ab",
            "e\u{301}",
            "é",
            "λx→y",
            "𝕀𝔽",
            &b"\x80"[..],
            ([], _) => '\0',
            ([], _) => Vec::new(),
            ([_, ..], 0) => Vec::new(),
            ([c, ..], 0) => *c,
            ([c, rest @ ..], 0) if c.len_utf8() as u64 <= b => {
            ([c, rest @ ..], a) => {
            ([c, rest @ ..], i) if i >= c.len_utf8() as u64 => {
            (APPEND, [s, t]) => Produced::Lit([*s, *t].concat()),
            (CHAR_AT, [s, i]) => {
            (COMPARE, [s, t]) => ord(s.cmp(t)),
            (CONS, [head, rest]) => [*head, *rest].concat(),
            (COUNT, [s]) => Produced::Lit(encode_u64(text(s).chars().count() as u64)),
            (FIND, [s, t]) => {
            (LEN, [s]) => Produced::Lit(encode_u64(s.len() as u64)),
            (NIL, []) => Vec::new(),
            (SLICE, [s, a, b]) => Produced::Lit(between(s, a, b).to_vec()),
            ),
            );
            );
            );
            // ("strings are ordered lexicographically by their byte values. This orders Unicode code
            // points based on their positions in the code charts": Rust's str)
            // positions past 2⁶⁴
            // what is looked for: every text of the corpus, and every run of up to three characters of `s` itself
            [] => 1,
            [c, rest @ ..] => c.len_utf8() as u64 + find(rest, t),
            _ => '\0',
            _ => 0,
            _ => panic!(
            _ => panic!("string: no operation #{op} of {} argument(s)", args.len()),
            _ if begins(s, t) => 0,
            APPEND => args[0].len() + args[1].len(),
            assert!(!Text.is_canonical(bytes), "{bytes:?}");
            assert!(Text.is_canonical(&b));
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(spelled, s.chars().collect::<Vec<_>>());
            assert_eq!(Text.cost(CHAR_AT, &[&long, &a]), 1);
            assert_eq!(Text.cost(SLICE, &[&long, &a, &b]), 1);
            assert_eq!(Text.parse(&Text.print(&b)), Some(b.clone()));
            assert_eq!(Text.reduce(COUNT, &[b]), num(chars.len()));
            assert_eq!(Text.reduce(SLICE, &[&long, &a, &b]), ten);
            assert_eq!(Text.reduce(SLICE, &[bytes, &encode_u64(0), far]), lit(s));
            assert_eq!(Text.reduce(SLICE, &[bytes, far, far]), lit(""));
            b"\xed\xa0\x80",
            b"\xf4\x90\x80\x80",
            b"a\xc0\x80",
            b"ab\xe2\x82",
            COMPARE => args[0].len().min(args[1].len()),
            COUNT => args[0].len(),
            FIND => args[0].len() + args[1].len(),
            for _ in 0..len {
            for a in 0..=bytes.len() as u64 + 2 {
            for i in 0..=b.len() as u64 + 2 {
            for t in corpus() {
            for t in texts.iter().cloned().chain(own) {
            let (a, b) = (encode_u64(i * 200), encode_u64(i * 200 + 10));
            let (b, chars) = (s.as_bytes(), s.chars().collect::<Vec<_>>());
            let (bytes, chars) = (s.as_bytes(), s.chars().collect::<Vec<_>>());
            let (mut b, mut spelled) = (s.clone().into_bytes(), Vec::new());
            let far: &[u8] = &[1; 20];
            let mut s = String::new();
            let own = runs.map(|(i, j)| chars[i..j].iter().collect::<String>());
            let runs =
            let ten = Produced::Lit("aλ→𝕀".as_bytes().to_vec());
            loop {
            match (s, t) {
            name: MODULE_NAME,
            None => Peeled {
            SLICE => between(args[0], args[1], args[2]).len(),
            Some(c) => {
            source: MODULE,
            v.push(s);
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
            },
        "string"
        "texts (Rust's str): `from Prim.Native.String use String` brings its String, a list of Chars, whose closed terms are literals, with ++ len count compare char_at slice find computed by Rust at literals and stuck on anything else, where their clauses are lemmas (trusted: Rust's str agrees with the checked bodies)"
        &["nat", "char"]
        &CHILDREN
        &OPS
        &SHAPE
        .map(String::from)
        .to_vec();
        // (some milliseconds; reading the 4,000,000 bytes at each of the 80,000 calls would be 320 GB)
        // a simple LCG walk over the scalar values, reproducible
        1 + bytes as u64 / 64
        ]
        ] {
        a += 1;
        antt_text::quoted::read(written).map(String::into_bytes)
        antt_text::quoted::write(text(bytes))
        assert!(took < std::time::Duration::from_secs(5), "{took:?}");
        b -= 1;
        fn begins(s: &[char], t: &[char]) -> bool {
        for bytes in [
        for i in 0..20_000u64 {
        for len in 0..40 {
        for s in &texts {
        for s in corpus() {
        for s in corpus() {
        let bytes = match op {
        let lit = |s: &str| Produced::Lit(s.as_bytes().to_vec());
        let lit = |s: &str| Produced::Lit(s.as_bytes().to_vec());
        let long = "aλ→𝕀".repeat(400_000).into_bytes();
        let mut v: Vec<String> = [
        let mut x = 12345u64;
        let num = |n: usize| Produced::Lit(encode_u64(n as u64));
        let texts = corpus();
        let took = watch.elapsed();
        let watch = std::time::Instant::now();
        match (con, fields) {
        match (op, args) {
        match (s, a) {
        match (s, i) {
        match s {
        match text(bytes).chars().next() {
        name: "Prim.Native.String.append",
        name: "Prim.Native.String.char_at",
        name: "Prim.Native.String.compare",
        name: "Prim.Native.String.count",
        name: "Prim.Native.String.find",
        name: "Prim.Native.String.len",
        name: "Prim.Native.String.slice",
        Some(NativeModule {
        Some(self)
        SORT
        source: include_str!("../modules/String/append.antt"),
        source: include_str!("../modules/String/char_at.antt"),
        source: include_str!("../modules/String/compare.antt"),
        source: include_str!("../modules/String/count.antt"),
        source: include_str!("../modules/String/find.antt"),
        source: include_str!("../modules/String/len.antt"),
        source: include_str!("../modules/String/slice.antt"),
        std::str::from_utf8(bytes).is_ok()
        true
        v
        Vec::new()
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
        };
    "Prim.Native.String.char_at",
    "Prim.Native.String.compare",
    "Prim.Native.String.count",
    "Prim.Native.String.find",
    "Prim.Native.String.len",
    "Prim.Native.String.slice",
    "Prim.Native.String.◌++◌",
    #[test]
    #[test]
    #[test]
    #[test]
    // (a byte `10xxxxxx` goes on with a character)
    // (a position past the text's end counts as the end)
    //! again here over `Vec<char>`.
    //! The laws the kernel relies on and cannot check, and each operation against the module's clauses, written
    /// `"" ↦ ([], [])`, `"cs" ↦ (◌∷◌, ["c", "s"])`.
    /// `char_at` by the module's three clauses.
    /// `find` by the module's two clauses, and `begins` by its three.
    /// `slice` by the module's three clauses.
    /// A quoted text.
    /// Steps charged: one, and one more for each 64 bytes that the operation reads or writes. `len` reads none of the
    /// text, `char_at` one character, and `slice` what it gives back.
    /// The empty text.
    /// Valid UTF-8.
    /// What is charged a step takes no time that grows with the text.
    fn a_character_or_a_short_slice_of_a_long_text_does_not_read_the_text() {
    fn char_at(s: &[char], i: u64) -> char {
    fn children(&self) -> &'static [NativeModule] {
    fn comes_with_antt(&self) -> bool {
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
    fn corpus() -> Vec<String> {
    fn cost(&self, op: usize, args: &[&[u8]]) -> u64 {
    fn find(s: &[char], t: &[char]) -> u64 {
    fn is_canonical(&self, bytes: &[u8]) -> bool {
    fn module(&self) -> Option<NativeModule> {
    fn name(&self) -> &'static str {
    fn ops(&self) -> &'static [&'static str] {
    fn parse(&self, written: &str) -> Option<Vec<u8>> {
    fn peel(&self, bytes: &[u8]) -> Peeled {
    fn peel_and_construct_are_inverse_and_the_expansion_is_the_list_of_characters() {
    fn print(&self, bytes: &[u8]) -> String {
    fn reduce(&self, op: usize, args: &[&[u8]]) -> Produced {
    fn requires(&self) -> &'static [&'static str] {
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
    fn shape(&self) -> &'static [&'static [Field]] {
    fn slice(s: &[char], a: u64, b: u64) -> Vec<char> {
    fn slice_and_find_are_the_modules_clauses_and_rusts_where_rust_answers() {
    fn sort(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn the_operations_are_the_modules_clauses() {
    fn witness(&self) -> Vec<u8> {
    i == 0 || i == s.len() || s.get(i).is_some_and(|b| b & 0xC0 != 0x80)
    let (mut a, mut b) = (within(a), within(b));
    let within = |i: &[u8]| position(i).map_or(s.len(), |i| i.min(s.len()));
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    NativeModule {
    s.get(a..b).unwrap_or(&[])
    small(i).and_then(|i| usize::try_from(i).ok())
    std::str::from_utf8(bytes).expect("string: a payload that is not UTF-8")
    use super::*;
    while !boundary(s, a) {
    while !boundary(s, b) {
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
    }
    }
    }
    }
    }
    }
    }
    }
    },
    },
    },
    },
    },
    },
    },
#[cfg(test)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! **The payload** is the text's UTF-8, canonical if it is valid (`str::from_utf8`, which refuses overlong forms,
//! `++ len count compare char_at slice find` natively at literals; on anything else they are stuck, and their clauses are
//! `string`: texts, by Rust's `str`. It binds `String` of its module [`MODULE`], a checked
//! A peel copies the rest of the text, so a walk by pattern matching is quadratic: walk by `char_at`.
//! data type `[] | c ∷ s` over `char`'s `Char`, whose closed constructor terms are then literals. It computes
//! lemmas.
//! surrogates and what is past 10FFFF). One byte string for one list of characters; there is no normalization.
/// `[]`'s and `◌∷◌`'s positions in the declaration, and their fields.
/// `nat`. It looks at no more than three bytes beside each position.
/// A payload of `nat` as a byte position. `None`: it is past every text's end.
/// and `cost` are handed.
/// It looks at one byte. (`text` reads the whole payload, so what is charged for less than that does not call it.)
/// The `string` extension.
/// The characters of the canonical payload `s` that lie whole between the byte positions `a` and `b`, two payloads of
/// The kernel name of the data type the literals inhabit.
/// The module's children, in the order in which they are checked: one for each operation whose clauses are a family of lemmas.
/// The module's definitions that compute natively at literals. An index here is what `reduce`
/// The module's name, as a file imports it.
/// The module's text, every definition checked by the kernel like a user's.
/// The text of a canonical payload.
/// Whether a character of the canonical payload `s` begins at byte `i`, or `s` ends there: Rust's `is_char_boundary`.
];
];
const SHAPE: [&[Field]; 2] = [&[], &[Field::Of("char"), Field::Own]];
fn between<'s>(s: &'s [u8], a: &[u8], b: &[u8]) -> &'s [u8] {
fn boundary(s: &[u8], i: usize) -> bool {
fn position(i: &[u8]) -> Option<usize> {
fn text(bytes: &[u8]) -> &str {
impl NativeExtension for Text {
impl ScalarLiterals for Text {
mod tests {
pub const APPEND: usize = 0;
pub const CHAR_AT: usize = 4;
pub const CHILDREN: [NativeModule; 7] = [
pub const COMPARE: usize = 3;
pub const CONS: u32 = 1;
pub const COUNT: usize = 2;
pub const FIND: usize = 6;
pub const LEN: usize = 1;
pub const MODULE: &str = include_str!("../modules/String.antt");
pub const MODULE_NAME: &str = "Prim.Native.String";
pub const NIL: u32 = 0;
pub const OPS: [&str; 7] = [
pub const SLICE: usize = 5;
pub const SORT: &str = "Prim.Native.String.String";
pub struct Text;
use antt_terms::native::{Field, NativeExtension, NativeModule, Peeled, Produced, ScalarLiterals};
use crate::nat::{encode_u64, ord, small};
}
}
}
}
}
}
}
