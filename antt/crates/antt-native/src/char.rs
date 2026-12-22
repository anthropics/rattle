











                "char: construct outside the shape [char n]: constructor #{con} with {} field(s)",
                continue;
                fields.len()
            &b""[..],
            );
            assert!(!Char.is_canonical(bytes), "{bytes:?}");
            assert!(Char.is_canonical(&b));
            assert_eq!((p.con, &*p.fields), (0, &[encode_u64(u64::from(n))][..]));
            assert_eq!(Char.construct(0, &[&p.fields[0]]), b);
            assert_eq!(Char.parse(&Char.print(&b)), Some(b));
            assert_eq!(Char.parse(text), None, "{text}");
            b"\x80",
            b"\xc0\x80",         // an overlong form of U+0000
            b"\xe2\x82",
            b"\xed\xa0\x80",     // the surrogate D800
            b"\xf4\x90\x80\x80", // 110000
            b"ab",
            con: 0,
            fields: vec![encode_u64(u64::from(u32::from(decode(bytes))))],
            let b = encode(c);
            let p = Char.peel(&b);
            let Some(c) = char::from_u32(n) else {
            name: MODULE_NAME,
            panic!(
            panic!("char: no operation #{op} of {} argument(s)", args.len());
            seen += 1;
            source: MODULE,
            };
        "char"
        "characters (Rust's char): `from Prim.Native.Char use Char` brings its Char, a Unicode scalar value, whose closed terms are literals, with len_utf8 computed by Rust at a literal and stuck on anything else (trusted: Rust's char agrees with the checked module)"
        &["nat"]
        &OPS
        &SHAPE
        (antt_text::quoted::read(text).map(String::into_bytes)).filter(|b| self.is_canonical(b))
        (Some(c), None) => c,
        ] {
        _ => panic!("char: a payload that is not the UTF-8 of one character"),
        antt_text::quoted::write(decode(bytes).encode_utf8(&mut [0; 4]))
        assert_eq!(seen, 0x11_0000 - 0x800);
        Char.construct(0, &[&encode_u64(0xD800)]);
        encode('\0')
        encode(scalar.expect("char: the module took for a scalar value a number that is none"))
        for bytes in [
        for n in 0..=0x11_0000u32 {
        for text in ["\"\"", "\"ab\"", "a", "97", "\"a"] {
        let (0, [c]) = (op, args) else {
        let (0, [n]) = (con, fields) else {
        let mut seen = 0;
        let scalar = small(n).and_then(|n| char::from_u32(u32::try_from(n).ok()?));
        Peeled {
        Produced::Lit(encode_u64(decode(c).len_utf8() as u64))
        Some(NativeModule {
        Some(self)
        SORT
        std::str::from_utf8(bytes).is_ok_and(|s| s.chars().count() == 1)
        true
        }
        }
        }
        }
        })
        };
        };
    #[should_panic(expected = "a number that is none")]
    #[test]
    #[test]
    #[test]
    //! The laws the kernel relies on and cannot check, over every scalar value.
    /// `(char, [n]) ↦` the character of number `n`. The kernel asks only where the module's `IsScalar n` has
    /// `c ↦ (char, [c's number])`.
    /// A quoted text of the one character.
    /// computed to the record type with no fields.
    /// U+0000.
    /// Valid UTF-8 of exactly one character.
    c.encode_utf8(&mut [0; 4]).as_bytes().to_vec()
    fn a_surrogate_is_not_constructed() {
    fn comes_with_antt(&self) -> bool {
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
    fn is_canonical(&self, bytes: &[u8]) -> bool {
    fn module(&self) -> Option<NativeModule> {
    fn name(&self) -> &'static str {
    fn ops(&self) -> &'static [&'static str] {
    fn parse(&self, text: &str) -> Option<Vec<u8>> {
    fn peel(&self, bytes: &[u8]) -> Peeled {
    fn print(&self, bytes: &[u8]) -> String {
    fn reduce(&self, op: usize, args: &[&[u8]]) -> Produced {
    fn requires(&self) -> &'static [&'static str] {
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
    fn shape(&self) -> &'static [&'static [Field]] {
    fn sort(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn the_payloads_are_the_scalar_values_and_peel_and_construct_are_inverse() {
    fn what_is_no_payload() {
    fn witness(&self) -> Vec<u8> {
    let mut chars = std::str::from_utf8(bytes).unwrap_or("").chars();
    match (chars.next(), chars.next()) {
    use super::*;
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
#[cfg(test)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! **The payload** is the character's UTF-8, one to four bytes. It is canonical if it is valid UTF-8 of exactly
//! `char`: Unicode scalar values, by Rust's `char`. It binds `Char` of its module [`MODULE`], a
//! `IsScalar`: the kernel asserts it of every literal that is opened.
//! checked data type `char : (n : ℕ) → IsScalar n → Char`, whose closed constructor terms are then literals. It
//! computes `len_utf8` natively at a literal.
//! exact set of values that may be encoded in UTF-8" (Rust's `char`). That set has to be the module's
//! one character, so a surrogate and a number past 10FFFF have no payload: "Unicode scalar values are also the
/// `char`'s fields: the number, and the proof that it is a scalar value.
/// The `char` extension.
/// The character of a canonical payload.
/// The kernel name of the data type the literals inhabit.
/// The module's definitions that compute natively at literals.
/// The module's name, as a file imports it.
/// The module's text, every definition checked by the kernel like a user's.
const SHAPE: [&[Field]; 1] = [&[Field::Of("nat"), Field::Proof]];
impl NativeExtension for Char {
impl ScalarLiterals for Char {
mod tests {
pub const MODULE: &str = include_str!("../modules/Char.antt");
pub const MODULE_NAME: &str = "Prim.Native.Char";
pub const OPS: [&str; 1] = ["Prim.Native.Char.len_utf8"];
pub const SORT: &str = "Prim.Native.Char.Char";
pub struct Char;
pub(crate) fn decode(bytes: &[u8]) -> char {
pub(crate) fn encode(c: char) -> Vec<u8> {
use antt_terms::native::{Field, NativeExtension, NativeModule, Peeled, Produced, ScalarLiterals};
use crate::nat::{encode_u64, small};
}
}
}
}
}
